"""Cover the entire long arrival prefix by a few simultaneous row returns."""
from pathlib import Path
import json
here=Path(__file__).resolve().parent
p,R,D=16,87866,29466
mask=(1<<(R+2))-1
ring=[0]*(p+1)
row=1;low=0;blocks=[]
for now in range(D+R+p+1):
    ring[now%(p+1)]=row
    t=now-p
    if t>=0 and t==D+low:
        diff=ring[t%(p+1)]^row
        first=(diff&-diff).bit_length()-1 if diff else R+2
        hi=min(first-1,R)
        assert low<=hi
        blocks.append({"first_age":low,"last_age":hi,"reference_time":t,"first_changed_bit":first})
        low=hi+1
        if low>R:break
    row=((row<<2)^((row<<1)|row))&mask
assert low==R+1
out={"spacing":p,"width_through":R,"earliest_plateau":D,"number_of_intervals":len(blocks),"windows":blocks}
(here/'gap16-prefix-cover.json').write_text(json.dumps(out,indent=2)+'\n')
print(len(blocks),[(i["first_age"],i["last_age"]) for i in blocks])
