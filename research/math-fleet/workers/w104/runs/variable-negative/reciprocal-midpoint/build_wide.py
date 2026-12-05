from pathlib import Path
P=Path(__file__).parent
s=(P/'search.cpp').read_text().split('static void trim(',1)[1];s='static void trim('+s
s=s[:s.index('static Elem sample(')]+'''static Elem sample(const Field& f,std::mt19937_64& rng){
    Elem v;for(int j=0;j<f.limbs;j++)v.w[j]=rng();v.w[f.limbs-1]&=f.mask;return v;
}
'''+s[s.index('static void roots('):]
s=s.replace('f.power(p.back(),f.mask-1)','f.inv(p.back())').replace('f.power(c,f.mask-1)','f.inv(c)').replace('f.power(n^c,f.mask-1)','f.inv(n^c)').replace('if(c<=1)','if(c==0||c==1)').replace('||m>=96','||m>=251||m<65').replace('Field f{int(m),low,(Elem(1)<<m)-1}', 'Field f(int(m),low)')
for x in ['a','a[i]','z','r','bb','aa','t']:s=s.replace('f.mul('+x+','+x+')','f.sq('+x+')')
(P/'wide.cpp').write_text('#include "wide.hpp"\n'+s)
