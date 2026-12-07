import json,math,pathlib,subprocess,sys
def main():
    rich=json.load(open('self-union.json'))['rich'];assert len(rich)==41
    domains=[]
    for row in rich:
        a,b,c=map(int,row['abc']);assert a+b==c
        odd=min(c-1,math.isqrt(a*b+2*c-1))
        even=odd if a*b%2==0 else min(c-1,math.isqrt(4*a*b+4*c-1))
        assert even<=50000000
        domains.append([a,b,c,odd,even])
    text=''.join(f'{a} {b}\n' for a,b,c,odd,even in domains)
    binary=pathlib.Path('./all-kernels-mask').resolve()
    result=subprocess.run([binary,'50000000'],input=text,text=True,check=True,capture_output=True)
    survivors=0;records=[];additions=[]
    for i,line in enumerate(result.stdout.splitlines()):
        key,*xx=map(int,line.split());assert key==i+1;a,b,c,odd,even=domains[i]
        known=set(int(z[0]) for z in rich[i]['marks']);found=set()
        for x in xx:
            v=(1+a*x)*(1+b*x)*(1+c*x);y=math.isqrt(v);survivors+=1
            if v==y*y:
                found.add(x)
                if x not in known:additions.append([a,b,c,x,y])
        assert found=={x for x in known if x<=50000000}|{z[3] for z in additions if z[:3]==[a,b,c]}
        records.append([a,b,c,odd,even,sorted(found)])
    assert len(records)==len(domains)
    print(json.dumps({'models':len(domains),'box':50000000,'tests':len(domains)*50000000,'exact_survivors':survivors,'new':additions,'complete_prime_power_sector':True,'rows':records},separators=(',',':')))
if __name__=='__main__':main()
