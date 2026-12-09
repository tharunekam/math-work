from pathlib import Path
base=Path('mixed23-base.cpp').read_text()
assert base.count('bool orientationClosure(const Req& req,U rem){')==1
base=base.replace('bool orientationClosure(const Req& req,U rem){','static U lastLo=0,lastHi=0;\nbool orientationClosure(const Req& req,U rem){')
assert base.count('if(newLo==lo&&newHi==hi)return true;')==1
base=base.replace('if(newLo==lo&&newHi==hi)return true;','if(newLo==lo&&newHi==hi){lastLo=lo;lastHi=hi;return true;}')
assert base.count('bool dfs(B&b,U rem)')==1
base=base.replace('bool dfs(B&b,U rem)',Path('coupled23.inc').read_text()+'\nbool dfs(B&b,U rem)')
base=base.replace('if(!mixed23Line(b,rem))return false;','if(!coupledLine(b,rem))return false;')
base=base.replace('||!mixed23Line(b,rem)','||!coupledLine(b,rem)')
Path('coupled-base.cpp').write_text(base)
d=Path('mixed23-driver.cpp').read_text().replace('mixed23-base.cpp','coupled-base.cpp').replace('cerr<<"mixed23_checks="<<checks23<<" mixed23_rejects="<<reject23','cerr<<"coupled_checks="<<coupledChecks<<" coupled_rejects="<<coupledRejects')
Path('coupled-driver.cpp').write_text(d)
