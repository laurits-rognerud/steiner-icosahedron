"""Run after lake build. Pass any Lake options before env via the script arguments."""
from pathlib import Path
import re,sys,subprocess
root=Path(__file__).resolve().parents[1]
audit=root/'scripts'/'Audit.lean'
required=set(re.findall(r'^#print axioms (\S+)',audit.read_text(),re.M))
allowed={'Classical.choice','propext','Quot.sound'}
text=subprocess.check_output(['lake',*sys.argv[1:],'env','lean','scripts/Audit.lean'],cwd=root,text=True)
print(text)
found=dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text))
found.update({name: '' for name in re.findall(r"'([^']+)' does not depend on any axioms",text)})
if set(found)!=required:
    raise SystemExit('Declaration mismatch: '+str(set(found)^required))
for k,v in found.items():
    unexpected={x.strip() for x in v.split(',') if x.strip()}-allowed
    if unexpected:
        raise SystemExit(f'{k} uses unexpected axioms {unexpected}')
print(f'PASS. Checked {len(required)} declarations.')
