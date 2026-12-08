from pathlib import Path
s=Path('fused-base.cpp').read_text()
s=s.replace('bool dfs(B&b,U rem)',Path('stripe.inc').read_text()+'\n'+ 'bool dfs(B&b,U rem)')
s=s.replace('if(!fusedOrientationLine(b,rem))return false;','if(!stripeLine(b,rem)||!fusedOrientationLine(b,rem))return false;')
s=s.replace('if(!fusedOrientationLine(b,rem)){badline++','if(!stripeLine(b,rem)||!fusedOrientationLine(b,rem)){badline++')
Path('stripe-base.cpp').write_text(s)
s=Path('fused-driver.cpp').read_text().replace('fused-base.cpp','stripe-base.cpp').replace('return 0;\n}', 'cerr<<"stripe_rejects="<<stripeRejects<<"\\n";return 0;\n}')
Path('stripe-driver.cpp').write_text(s)
