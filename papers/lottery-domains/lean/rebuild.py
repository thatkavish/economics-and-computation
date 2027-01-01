"""Build in an empty temporary directory with a fresh set of compiled modules."""
from pathlib import Path
import os, subprocess, shutil, tempfile
base=Path(__file__).resolve().parent
(base/'.lake').mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=base/'.lake') as d:
    tmp=Path(d)
    for p in ['lean-toolchain','lakefile.toml','lake-manifest.json','Check.lean','Challenge.lean',
              'Support.lean','check.sh','check-local.sh','export-local.sh','controls.py',
              'comparator.json','nanoda.json']:
        shutil.copy2(base/p,tmp/p)
    shutil.copytree(base/'Support',tmp/'Support')
    env=dict(os.environ)
    env.pop('LEAN_PATH',None)
    env['TMPDIR']=str(tmp)
    subprocess.run(['sh','check-local.sh'],cwd=tmp,env=env,check=True)
print('Fresh source replay passed. Four holes belong to the standalone reference module.')
