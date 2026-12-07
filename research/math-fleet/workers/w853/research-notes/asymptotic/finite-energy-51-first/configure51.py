from pathlib import Path
import re
p=Path(__file__).resolve().parent;a=p/'research-notes/asymptotic';b=p.parent/'order52/packet';c=p.parent/'order53/packet'
def changed(s,items):
 return re.sub('|'.join(re.escape(x) for x in sorted(items,key=len,reverse=True)),lambda m:items[m[0]],s)
coef={'1193186062639':'1193232823259','.06536':'.06537','.06539':'.06540','1193200000000':'1193250000000','1.19320':'1.19325','31149':'31151','31151':'31153','6536':'6537','6539':'6540','6558000000000':'6689000000000','197000000000':'204000000000','25593':'25595','281887000':'281712000','145000000000':'148000000000','140000000000':'142000000000','(145,prefixRaw)':'(148,prefixRaw)','(140,power(high,2))':'(142,power(high,2))','[478,504,706,886]':'[479,504,706,912]'}
general={'52,52':'51,51','52-52':'51-51','N=52,U=52':'N=51,U=51','n=52;n<=52':'n=51;n<=51','const n=52':'const n=51','N!==52':'N!==51','[52]':'[51]','small-fine-probe-52':'small-fine-probe-51','profile,52,cap':'profile,51,cap','raw.bounds(52n':'raw.bounds(51n'}
for t in ['setup-domain','calibrate-domain53','check-overlay-domain','common-proposals55','block-without-capacity','build-block-capacity-join','coupled-energy-handoff','dense-local-primitive54','local-primitive-54','make-medium53','prepare-past53','static55','threshold-grid','strengthen-primitives','joint-primitive-cells','references52']:
 s=changed((b/(t+'.js')).read_text(),{**general,**coef});(a/(t+'.js')).write_text(s)
# Preserve literal shelf endpoints in all replacements; only the dimension arguments change.
s=(c/'full-odd-block-conditional.js').read_text()
s=changed(s,{'[53,53]':'[51,51]','n,53)':'n,51)','verify(profile,53,cap)':'verify(profile,n,cap)','raw.bounds(53n':'raw.bounds(BigInt(n)','q("1.19315")':'q("1.19325")'})
(a/'full-odd-block-conditional.js').write_text(s)
s=(c/'high-reflected53.js').read_text();s=changed(s,{"[hi,'53']":"[hi,'51']",'mixed(53,53,':'mixed(51,51,','verify(profile,53,':'verify(profile,51,','[53,53]':'[51,51]','1193141364729':'1193232823259'})
(a/'high-reflected51.js').write_text(s)

t=a/'static55.js';s=t.read_text().replace('thresholds.filter(a=>!a[2])','thresholds.filter(a=>!a[2]&&a[0]<=180)')
s+="\nconst refl=require('./reflection-scale').panel(51);if(refl.initial!==1432||refl.finalThreshold>468||468000>180*51*51)throw Error('reflection scale bridge');fs.writeFileSync('reflection-ladder51.json',JSON.stringify(refl));"
t.write_text(s)
