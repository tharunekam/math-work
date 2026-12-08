from pathlib import Path
s=Path('fused-base.cpp').read_text();p=s.index('bool fusedOrientationLine(');s=s[:p]+Path('component.inc').read_text()+s[p:]
a='if(!orientationClosure(req,rem)){++orientationRejects;return false;}'
assert s.count(a)==1
s=s.replace(a,'if(!componentLine(b,rem))return false;\n '+a,1)
Path('component-base.cpp').write_text(s)
s=Path('fused-driver.cpp').read_text().replace('"fused-base.cpp"','"component-base.cpp"')
s=s.replace('return 0;\n}', 'cerr<<"component_splits="<<componentSplits<<" component_rejects="<<componentRejects<<"\\n";\nreturn 0;\n}')
Path('component-driver.cpp').write_text(s)
