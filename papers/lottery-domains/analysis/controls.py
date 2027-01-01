"""Check independent spec scope. Require rejection of four economic mutations."""
import json
from pathlib import Path
import re
import subprocess


def require(condition, message):
    if not condition:
        raise SystemExit(message)


spec = Path('RealChallenge.lean').read_text()
config = json.loads(Path('comparator.json').read_text())
targets = json.loads(Path('../lean/comparator.json').read_text())['theorem_names'] + [
    'Sharp.sharp_correlated', 'Sharp.sharp_independent', 'Sharp.simple_sharp', 'Sharp.simple_optimal']
require(config['theorem_names'] == targets, 'unexpected comparison scope')
require(config['permitted_axioms'] == ['propext', 'Classical.choice', 'Quot.sound'], 'axiom list')
require(config['challenge_module'] == 'RealChallenge' and config['solution_module'] == 'Sharp',
        'unexpected module names')
require(spec.count('  sorry') == len(targets), 'unexpected reference holes')
require(re.findall(r'^(?:public )?import (.*)$', spec, re.M) ==
        ['Mathlib.Basic.Real.Basic'], 'unexpected reference import')
for path in [Path('Sharp.lean'), *Path('Sharp').glob('*.lean')]:
    require(not re.search(r'\b(sorry|admit|axiom|native_decide|RealChallenge)\b', path.read_text()),
            f'check dependency in {path}')


def verify(name, args, old, new):
    theorem = spec.split('theorem ' + name, 1)[1].split(':= by', 1)[0]
    require(theorem.count(old) == 1, f'unexpected {name} statement')
    for changed in (False, True):
        statement = theorem.replace(old, new) if changed else theorem
        source = ('import Sharp\nopen Support Support.Binary Sharp\nexample' + statement +
                  ':= Sharp.' + name + args + '\n')
        result = subprocess.run(['lake', 'env', 'lean', '--stdin'], input=source,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if changed:
            require(result.returncode == 1 and 'type mismatch' in result.stdout.lower(), result.stdout)
            print('Rejected the intentional change in', name, old, 'to', new, flush=True)
        else:
            require(result.returncode == 0, result.stdout)


verify('sharp_correlated', '', 'Tight false', 'Tight true')
verify('sharp_independent', '', 'Tight true (1+q^5)', 'Tight true (1+q^6)')
verify('simple_sharp', ' q hq hqe', 'SimpleTight (1+q^5)', 'SimpleTight (1+q^6)')
verify('simple_optimal', ' a c t w hv', ' ∨', ' ∧')
