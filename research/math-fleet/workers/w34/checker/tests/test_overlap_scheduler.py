#!/usr/bin/env python3
"""Exercise worker scheduling with a fake Lean executable and compare against the archived serial driver."""
import contextlib,hashlib,io,json,os,pathlib,sys,tempfile,textwrap
if len(sys.argv) != 3:
    raise SystemExit("usage: test_overlap_scheduler.py PREVIOUS_DRIVER CURRENT_DRIVER")
old, new = [pathlib.Path(p).read_text() for p in sys.argv[1:]]
begin = old.index("            for i, (spec, local) in enumerate(copied):")
end = old.index("            require(snapshot(formal) == before", begin)
block = old[begin:end]
fake = "#!/usr/bin/env python3\nimport os\nfrom pathlib import Path\nimport re\nimport sys\nimport time\nargs = sys.argv[1:]\nwork = Path(args[0].split(\"=\", 1)[1])\nif \"-o\" in args:\n    src = Path(args[-1])\n    name = src.stem\n    if name == \"W34B\" and os.getenv(\"OVERLAP\") == \"1\":\n        deadline = time.monotonic() + 4\n        while not (work / \"audit-started\").exists() and time.monotonic() < deadline:\n            time.sleep(0.01)\n        assert (work / \"audit-started\").is_file()\n        (work / \"coincided\").write_text(\"yes\")\n    if name == \"W34Bad\":\n        print(\"fixture direct compilation failure\")\n        sys.exit(1)\n    if name == \"W34Timeout\":\n        time.sleep(3)\n    for dep in re.findall(r\"^import (W34\\w+)$\", src.read_text(), re.M):\n        if not (work / (dep + \".olean\")).is_file():\n            print(\"fixture missing compiled dependency \" + dep)\n            sys.exit(1)\n    Path(args[args.index(\"-o\") + 1]).write_text(name)\n    if name == \"W34B\":\n        print(\"fixture compile warning\")\nelse:\n    check = Path(args[-1]).read_text()\n    name = re.search(r\"^import (W34\\w+)$\", check, re.M)[1]\n    assert (work / (name + \".olean\")).is_file()\n    if name == \"W34A\" and os.getenv(\"OVERLAP\") == \"1\":\n        (work / \"audit-started\").write_text(\"yes\")\n        deadline = time.monotonic() + 4\n        while not (work / \"coincided\").exists() and time.monotonic() < deadline:\n            time.sleep(0.01)\n        assert (work / \"coincided\").is_file()\n    ax = \"sorryAx\" if name == \"W34BadAudit\" else \"propext\"\n    for decl in re.findall(r\"^#print axioms ([\\w.]+)$\", check, re.M):\n        print(\"'\" + decl + \"' depends on axioms: [\" + ax + \"]\")\n"
root = os.environ.get('TMPDIR')
results = []
specs = [('W34A',[]), ('W34B',['W34A']), ('W34Bad',[]), ('W34Dep',['W34Bad']), ('W34BadAudit',[]), ('W34Timeout',[]), ('W34Final',['W34B'])]
with tempfile.TemporaryDirectory(dir=root,prefix='w34-scheduler-') as tmp:
    base=pathlib.Path(tmp)
    stub=base/'lean'
    stub.write_text(fake);stub.chmod(0o755)
    for index,s in enumerate([old,new]):
        d={'__name__':'devdriver'}
        exec(compile(s,'driver.py','exec'),d)
        if index==0:
            oldrun='def check_modules(copied,work,formal,env,out,timeout,receipt):\n'+textwrap.indent(textwrap.dedent(block),'    ')
            exec(compile(oldrun,'baseline.py','exec'),d)
        folder=base/str(index);folder.mkdir();work=folder/'work';work.mkdir();formal=folder/'runtime';formal.mkdir();out=folder/'out';out.mkdir()
        copied=[]
        for name,deps in specs:
            src=work/(name+'.lean');src.write_text(''.join('import '+i+'\n' for i in deps)+ 'theorem term : True := True.intro\n')
            copied.append((dict(module=name,source=src.name,sha256=hashlib.sha256(src.read_bytes()).hexdigest(),declarations=[name+'.term']),src))
        env={**os.environ,'PATH':str(base)+os.pathsep+os.environ['PATH'],'OVERLAP':str(index)}
        receipt={'modules':[]}
        with contextlib.redirect_stdout(io.StringIO()): d['check_modules'](copied,work,formal,env,out,1,receipt)
        assert [r['module'] for r in receipt['modules']]==[n for n,_ in specs]
        assert [r['status'] for r in receipt['modules']]==['compiled_and_audited','compiled_and_audited','failed','failed','failed','failed','compiled_and_audited']
        assert receipt['modules'][4]['error'].startswith('disallowed axioms')
        assert receipt['modules'][5]['error']=='compile exited 124'
        assert not (out/'module-2'/'axioms.log').exists()
        assert (out/'module-3'/'compile.log').read_text()=='fixture missing compiled dependency W34Bad\n'
        assert (out/'module-1'/'compile.log').read_text()=='fixture compile warning\n'
        assert (work/'coincided').exists()==bool(index)
        artifacts={}
        invocations={}
        for fn in out.rglob('*'):
            if not fn.is_file():continue
            n=fn.relative_to(out).as_posix()
            if n.endswith('.invocation.json'):
                v=json.loads(fn.read_text());v.pop('elapsed_seconds');v['cwd']=v['cwd'].replace(str(folder),'$ROOT');v['argv']=[x.replace(str(folder),'$ROOT') for x in v['argv']]
                invocations[n]=v
            else: artifacts[n]=fn.read_bytes()
        results.append((receipt,artifacts,invocations))
    assert results[0]==results[1]
    print(json.dumps({'fixture_modules':len(specs),'matching_text_artifacts':len(results[0][1]),'matching_invocations_except_elapsed_and_temp_paths':len(results[0][2]),'checks':['pass','warning','direct failure','dependent failure','forbidden transitive axiom','subprocess timeout 124','success after failures','adjacent compiler and prior audit proved to overlap','ordered receipt and original artifact names']}))
