from pathlib import Path
s=Path('fused-base.cpp').read_text()
a='bool orientationClosure(const Req& req,U rem){\n U lo=rem,hi=rem;'
assert s.count(a)==1
s=s.replace(a,'bool orientationClosureMasked(const Req& req,U rem,U lo,U hi){',1)
p=s.index('Req orientationRequirements(')
s=s[:p]+'bool orientationClosure(const Req& req,U rem){return orientationClosureMasked(req,rem,rem,rem);}\n'+Path('geometry.inc').read_text()+s[p:]
a='if(!orientationClosure(req,rem)){++orientationRejects;return false;}'
assert s.count(a)==1
s=s.replace(a,'if(!geometryOrientation(b,req,rem))return false;',1)
Path('geometry-base.cpp').write_text(s)
s=Path('fused-driver.cpp').read_text().replace('"fused-base.cpp"','"geometry-base.cpp"')
s=s.replace('return 0;\n}', 'cerr<<"geometry_rejects="<<geometryRejects<<" geometry_removed="<<geometryRemoved<<"\\n";\nreturn 0;\n}')
Path('geometry-driver.cpp').write_text(s)
