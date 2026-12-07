import hashlib,json,os,pathlib,subprocess,sys
root=pathlib.Path(__file__).resolve().parent
project=pathlib.Path(sys.argv[1]).resolve()
m=json.loads((root/'manifest.json').read_bytes())
def call(args,**kwargs):
    return subprocess.check_output(args,text=True,**kwargs).strip()
assert call(['git','rev-parse','HEAD'],cwd=project)==m['formal_conjectures']
env=os.environ.copy()
env['ELAN_TOOLCHAIN']=(project/'lean-toolchain').read_text().strip()
subprocess.run(['lake','build',*('+'+n for n in m['external_imports'])],cwd=project,env=env,check=True)
env['LEAN_PATH']=str(root)+os.pathsep+call(['lake','env','printenv','LEAN_PATH'],cwd=project,env=env)
assert call(['lean','--version'],cwd=project,env=env)==m['lean_version']
for name in m['build_order']:
    rel=pathlib.Path(*name.split('.'))
    src=rel.with_suffix('.lean')
    assert hashlib.sha256((root/src).read_bytes()).hexdigest()==m['source_sha256'][name]
    subprocess.run(['lean','-j1','--json','-DautoImplicit=false','-o',str(rel.with_suffix('.olean')),str(src)],cwd=root,env=env,check=True)
