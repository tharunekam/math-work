"""Stock check for the shape-dimension theorem and its physical Erdős 132 corollary."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=Path(os.environ['GITHUB_WORKSPACE'])
BUILD=ROOT/'shape-build'
OUT=ROOT/'shape-receipts'
PINNED={"CollinearRare":{"repository":"tharunekam/math-work","ref":"e27092fdbc5980831f626931a15f1a883f8d4f67","path":"research/math-fleet/workers/w50/runs/20261204-erdos132/lines/CollinearRare.lean","sha256":"94bfdc2f4b1777aca25d0144baaa31bd4eea64f7943e38ecef601a04edb14971"},"OMAStatements.S_erdos_132":{"repository":"lefttosolve2/open-math-agents","ref":"fd56bd4e7fe6894aac9b412cd5ccce3ece352e42","path":"statements/erdos-132.lean","sha256":"8bc4cd828d5ce8c1eb735ea4b3e9771e7acd40d8ff26b0c9601645192123efb2"},"FrequencyBudget":{"repository":"tharunekam/math-work","ref":"e27092fdbc5980831f626931a15f1a883f8d4f67","path":"research/math-fleet/workers/w50/runs/20261204-erdos132/finite/FrequencyBudget.lean","sha256":"18ba9f50aba6a8887ede113785e4654550cbc12c1fb7625246a340bdb9d08c6b"}}
ALLOWED={'propext','Classical.choice','Quot.sound'}
MODULES=[
    ('OMAStatements.S_erdos_132',[]), ('CollinearRare',[]), ('FrequencyBudget',[]),
    ('GeneratedSubfieldRank',[]), ('ShapeDimensionBudget',['one_parameter','two_parameters','counterexample_dimension','generic_equality']),
    ('ShapeLineCircle',['line_circle','spoke_and_difference','no_two_old','no_equal_spokes_of_old']),
    ('ShapeCircumcenter',['three_equal']), ('ShapeSpokeCounts',['half_new_spokes']),
    ('ShapeTwoParameters',['closed_constructed','pair_no_old','pair_no_collision','all_new_spokes']),
    ('ShapeConstruction',['sparse_own_coordinates']), ('ShapeRank',['normalized']),
    ('ShapeNormalization',['arbitrary_shape']), ('ShapeRareDistances',['actual_ratios','shape_bound','two_rare_of_shape']),
    ('IntrinsicShape',['sameField','equals_anchor','bound','two_rare','counterexample_rank']),
]


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def filtered(txt):
    out=[]; i=0; nesting=0; string=False
    while i<len(txt):
        if nesting:
            if txt.startswith("/-",i): nesting+=1; i+=2
            elif txt.startswith("-/",i): nesting-=1; i+=2
            else:
                if txt[i]=="\n": out.append("\n")
                i+=1
        elif string:
            if txt[i]=="\\": i+=2
            elif txt[i]=='"': string=False; i+=1
            else: i+=1
        elif txt.startswith("/-",i): nesting=1; out.append(" "); i+=2
        elif txt.startswith("--",i):
            pos=txt.find("\n",i)
            i=len(txt) if pos<0 else pos
        elif txt[i]=='"': string=True; out.append('""'); i+=1
        else: out.append(txt[i]); i+=1
    if nesting or string: raise ValueError("unterminated source comment or string")
    return "".join(out)


def run():
    BUILD.mkdir(exist_ok=True)
    OUT.mkdir(exist_ok=True)
    env=os.environ.copy()
    env['LEAN_PATH']=str(BUILD)+os.pathsep+env['LEAN_PATH']
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    if '4.33.1' not in version or '819816b2e0a3' not in version:
        raise ValueError(version)
    mathlib=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT/'formal/.lake/packages/mathlib',text=True).strip()
    if mathlib!='0df444a360eaa60ab8c11dca51a86af692955474':
        raise ValueError(mathlib)
    records=[]
    for module,required in MODULES:
        local=Path(*module.split('.')).with_suffix('.lean')
        target=BUILD/local
        target.parent.mkdir(parents=True,exist_ok=True)
        if module in PINNED:
            meta=PINNED[module]
            endpoint=f"repos/{meta['repository']}/contents/{meta['path']}?ref={meta['ref']}"
            if 'verified_local' in meta:
                raw=(ROOT/'evidence'/meta['verified_local']).read_bytes()
            else:
                raw=subprocess.check_output(['gh','api','-H','Accept: application/vnd.github.raw+json',endpoint])
            if digest(raw)!=meta['sha256']:
                raise ValueError('source SHA256 mismatch '+module)
            if module=='OMAStatements.S_erdos_132':
                (OUT/'canonical-original.lean').write_bytes(raw)
                raw,count=re.subn(rb'^theorem main :\n([\s\S]*?) := by\n  sorry\n',lambda m:b'def targetStatement : Prop :=\n'+m[1]+b'\n',raw,flags=re.M)
                if count!=1 or digest(raw)!='5e1d418f1ae8bb7d965320dbabcf386d72b0a67a93e68ead22095fcb5109dc70':
                    raise ValueError('unexpected canonical conjecture projection')
        elif module=='GeneratedSubfieldRank':
            raw=(HERE.parent.parent/'finite'/local.name).read_bytes()
            if digest(raw)!='1bc6cded679360880442dc04ed3809f99481cd11e0af07e5de4d5a496c2afb94':
                raise ValueError('finite-generation provider changed')
        else:
            raw=(HERE/local.name).read_bytes()
        target.write_bytes(raw)
        if re.search(r'\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe)\b',filtered(raw.decode())):
            raise ValueError('unexpected proof token '+module)
        cmd=['lean','-j1','-o',str(local.with_suffix('.olean')),str(local)]
        result=subprocess.run(cmd,cwd=BUILD,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        text=result.stdout
        (OUT/(module+'.log')).write_text(text)
        names=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text)
        reports={name:sorted({x.strip() for x in values.split(',') if x.strip()}) for name,values in names}
        valid=all(set(xs)<=ALLOWED for xs in reports.values()) and all(any(name.endswith('.'+end) for name in reports) for end in required)
        record={'module':module,'command':cmd,'source_sha256':digest(raw),'exit_status':result.returncode,
                'axioms':reports,'verified':result.returncode==0 and valid}
        records.append(record)
        print(module,record['exit_status'],record['verified'],flush=True)
        if not record['verified']:
            print(text[-3500:],flush=True)
        (OUT/'receipt.json').write_text(json.dumps({'version':version,'mathlib':mathlib,'git_sha':env['GITHUB_SHA'],'modules':records},indent=2))
    return int(not all(r['verified'] for r in records))


if __name__=='__main__':
    sys.exit(run())
