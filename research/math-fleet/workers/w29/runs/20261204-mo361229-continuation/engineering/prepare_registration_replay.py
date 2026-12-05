"""Create a research fixture that checks each positive registration input against its actual parent."""
from pathlib import Path
from zipfile import ZipFile
import argparse,hashlib,json,shutil
args=argparse.ArgumentParser()
args.add_argument('receipt',type=Path)
args.add_argument('--repo',type=Path,required=True)
a=args.parse_args();repo=a.repo;worker=repo/'research/math-fleet/workers/w29'
tree=worker/'runs/20261204-mo361229-continuation/reduction-candidate'
lane=worker/'verification-registration-tree';lane.mkdir(exist_ok=True)
paths=['reductions/mo-361229.R1.lean','proofs/mo-361229.R1.H1.lean','reductions/mo-361229.R1.H2.R1.lean',*[f'proofs/mo-361229.R1.H2.R1.H{i}.lean' for i in range(1,4)]]
names=['OMAReductions/R_mo_361229_R1','Reducedness','OMAReductions/R_mo_361229_R1_H2_R1','Bertini','MonicCount','ComponentTransfer']
manifest=[]
for path,module in zip(paths,names):
    root='OMA.'+module.split('/')[1]+'.main' if path.startswith('reductions/') else 'OMA.solution'
    manifest.append(dict(path=path,module=module,root=root,sha256=hashlib.sha256((tree/path).read_bytes()).hexdigest()))
with ZipFile(a.receipt) as z:
    common=z.read('driver.py')
    driver=z.read('probe_driver.py').decode()
    q=json.loads(z.read('probe_request.json'))
(lane/'driver.py').write_bytes(common)
shutil.copyfile(worker/'verification-bertini/elan-init.sh',lane/'elan-init.sh')
raw=(tree/paths[0]).read_bytes();(lane/'probe.lean').write_bytes(raw)
q.pop('research_modules')
q.update(source_sha256=hashlib.sha256(raw).hexdigest(),registration_candidates=manifest,
         purpose='Compile the positive registration tree with its actual, staged ancestor reductions before publication.',
         requested_helper_axiom_reports=['OMA.R_mo_361229_R1.main','OMA.R_mo_361229_R1_H2_R1.main','OMA.solution'])
(lane/'probe_request.json').write_text(json.dumps(q,indent=2)+'\n')
helper='''
def staged_candidates(request, packet, destination, results):
    base = packet.parent / "runs/20261204-mo361229-continuation/reduction-candidate"
    (destination / "OMAReductions").mkdir(parents=True)
    names = []
    for item in request["registration_candidates"]:
        source = relative(base, item["path"])
        module = item["module"]
        require(re.fullmatch(r"(?:OMAReductions/)?[A-Za-z0-9_]+", module) is not None, "bad module name")
        require(re.fullmatch(r"OMA[.][A-Za-z0-9_.]+", item["root"]) is not None, "bad axiom query")
        require(identity(source)["sha256"] == item["sha256"], "registration source changed")
        require(source.stat().st_size <= 524288, "registration source exceeds upstream default")
        archived = results / "registered-sources" / item["path"]
        archived.parent.mkdir(parents=True, exist_ok=True)
        archived.write_bytes(source.read_bytes())
        candidate = destination / (module + ".lean")
        candidate.write_bytes(source.read_bytes() + ("\\n#print axioms " + item["root"] + "\\n").encode())
        names.append(module)
    require(len(names) == len(set(names)), "repeated registration candidate")
    return names

'''
pos=driver.index('def request_at(packet):');driver=driver[:pos]+helper+driver[pos:]
i=driver.index('        if dependencies:\n            # Each source compiles');j=driver.index('        rc = invoke',i)
shell='''        fixture = temp / "registered-candidates"
        names = staged_candidates(request, packet, fixture, results)
        (sandbox_out / "OMAReductions").mkdir(exist_ok=True)
        argv[argv.index(str(packet) + ":/probe:ro")] = str(fixture) + ":/probe:ro"
        compile_candidates = """
set -u
export LEAN_PATH="/out:${LEAN_PATH:-}"
status=0
for name in "$@"; do
    options=""
    case "$name" in
        OMAReductions/*) options="-DautoImplicit=false -DrelaxedAutoImplicit=false" ;;
    esac
    if ! lean -j1 --json $options --root=/probe -o "/out/$name.olean" "/probe/$name.lean"; then
        status=1
    fi
done
exit "$status"
"""
        argv = argv[:-4] + ["sh", "-c", compile_candidates, "registered-sources", *names]
'''
driver=driver[:i]+shell+driver[j:]
i=driver.index('        if dependencies:\n            research_modules(request, packet)');j=driver.index('        outcome.update(compiler_exit_code=',i)
driver=driver[:i]+'''        write_json(results / "registration-compiled-identities.json", {
            name: identity(sandbox_out / (name + ".olean")) if (sandbox_out / (name + ".olean")).exists() else None
            for name in names})
'''+driver[j:]
(lane/'probe_driver.py').write_text(driver)
workflow=(repo/'.github/workflows/w29-bertini.yml').read_text().replace('bertini','registration-tree')
needle='            /research/math-fleet/workers/w29/verification-registration-tree/'
workflow=workflow.replace(needle,needle+'\n            /research/math-fleet/workers/w29/runs/20261204-mo361229-continuation/reduction-candidate/')
(repo/'.github/workflows/w29-registration-tree.yml').write_text(workflow)
files=[*(tree/p for p in paths[2:]),worker/'runs/20261204-mo361229-continuation/engineering/prepare_positive_registration.py',worker/'runs/20261204-mo361229-continuation/engineering/prepare_registration_replay.py',*(lane/n for n in ['elan-init.sh','driver.py','probe.lean','probe_driver.py','probe_request.json']),repo/'.github/workflows/w29-registration-tree.yml']
print(json.dumps([dict(path=str(p.relative_to(repo)),old=None) for p in files]))
