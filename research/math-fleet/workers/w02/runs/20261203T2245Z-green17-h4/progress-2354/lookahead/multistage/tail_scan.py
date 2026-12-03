"""Specialize the multistage enumerator to actual coordinates measured to the red endpoint."""
from pathlib import Path
p=Path(__file__).resolve().parent
s=(p/'motifs.cpp').read_text()
s=s.replace('if(x+O>=0&&x+O<N)','if(x>=0&&x<=278)')
s=s.replace('for(int x:seed)addred(scale*x);','for(int x:seed)addred(scale*x); addblue(1);addblue(2);')
s=s.replace('if(a<0||a+16*d>=N||!one[a])continue;','if(a<O||a+16*d>O+278||!one[a])continue;')
a=s.index('        if(accumulate(');b=s.index('return;',s.index('check(1);check(2);',a))+len('return;')
s=s[:a]+'        check(1);return;'+s[b:]
s=s.replace('rec(1);','rec(3);')
(p/'tail_scan.cpp').write_text(s)
