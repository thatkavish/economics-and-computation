"""Check the theorem statements on the actual solution. Require deliberate mismatches to fail."""
import json
from pathlib import Path
import re
import subprocess
challenge=Path("Challenge.lean").read_text()
config=json.loads(Path("comparator.json").read_text())
proof_files=[Path("Support.lean"), *Path("Support").rglob("*.lean")]
def require(ok,msg):
    if not ok: raise ValueError(msg)
require(challenge.count("  sorry\n")==5,"expected exactly five reference holes")
require(challenge.startswith("module\npublic import Std\n"),"expected Std-only reference")
require(len(challenge.encode())<=102400 and len(challenge.splitlines())<=1000,"reference too long")
for p in proof_files:
    s=p.read_text()
    require(s.startswith("module\n") and len(s.splitlines())<=10000,"size or module header "+str(p))
    s=re.sub(r"/-.*?-/|--[^\n]*","",s,flags=re.S)
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|Challenge)\b",s),str(p))
require(config["permitted_axioms"]==["propext","Classical.choice","Quot.sound"],"axiom list")
require(config["theorem_names"]==["Support.classification","Support.Binary.exact_binary",
        "Support.Binary.universal_binary","Support.Binary.universal_product",
        "Support.FourTypes.four_are_necessary"],"theorem list")
print("Checked module headers, sizes, reference holes and configured scope.",flush=True)
prologue="""import Support
namespace Support.Binary
open Lean Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
"""
criterion="example "+challenge.split("theorem universal_binary ")[1].split(":= by")[0]+":= universal_binary a c t ha hc ht ht'\n"
catalogue="""example (a c t : K) (w : Four K) (hw : valid a c t w) :
    Exact false (μ a c t w) w (mix a c t ++ det a c t) :=
  (exact_binary a c t w hw).2
"""
def verify(statement,source,changed):
    require(statement.count(source)==1,"unexpected control target")
    for wrong in [False,True]:
        s=statement.replace(source,changed) if wrong else statement
        test=subprocess.run(["lake","env","lean","--stdin"],input=prologue+s+"end Support.Binary\n",
                 text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if wrong:
            require(test.returncode==1 and "type mismatch" in test.stdout.lower(),test.stdout)
            print("Lean rejected the intentional change",repr(source),"to",repr(changed),flush=True)
        else:
            require(test.returncode==0,test.stdout)
verify(criterion,"a = 0 ∨ t = 1","a = 0 ∧ t = 1")
verify(catalogue,"mix a c t ++ det a c t","det a c t")

product="example "+challenge.split("theorem universal_product ")[1].split(":= by")[0]+":= universal_product a c t ha hc ht ht'\n"
verify(product,"w.l * w.e = w.i * w.j → ","")
verify(product,"a = 0 ∨ c = 0 ∨ t = 1","a = 0 ∨ t = 1")

# The theorem must include every deletion as well as both exact optima.
prologue += "open Support.FourTypes\n"
four="example "+challenge.split("theorem four_are_necessary ")[1].split(":= by")[0]+":= @Support.FourTypes.four_are_necessary K _ _ _ _ _ _\n"
verify(four,"Optimum false (exampleLaw K) 9","Optimum false (exampleLaw K) 8")
verify(four,"Safe3 (B K) (H K) (L K)","Safe3 (A K) (H K) (L K)")
