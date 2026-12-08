"""Replay the CP51 exact Gram checker on the next, separately identified W05 row."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json

BASE = Path("research/math-fleet/workers/w9061612")
def load(name,path):
    spec=spec_from_file_location(name,path)
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def main():
    checker=load("cp51_gram",BASE/"cp51/verify_word.py")
    w05=checker.W05
    audit_path=w05/"resume_20261205/guarded_256_33/audit_256.py"
    checker.checked(audit_path,"c45d375119571d8437c64384377a27fd10604e4f")
    audit=load("w05_audit",audit_path)
    source=w05/"resume_20261206/w05-hosted-47666021395-1/new-word-results40.json"
    rows=json.loads(checker.checked(source,"50fed7264de8a6dd8985d4d4b846573fe3a55b0a"))
    row,=[r for r in rows if r["J"]==[0,1,4] and r["mask"]==19 and r["word"]=="0210200120210"]
    result=checker.verify(row,(3,5,10,12),audit)
    assert result["word"]=="0210200120210"
    print(json.dumps(result,indent=2))

if __name__=="__main__":
    main()
