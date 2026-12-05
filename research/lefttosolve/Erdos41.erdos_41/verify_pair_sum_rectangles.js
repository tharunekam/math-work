function pairSites(a) {
  const s=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)s.add(a[i]+a[j]);
  return s;
}
function b3(a) {
  const used=new Set();
  for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){
    const t=a[i]+a[j]+a[k];if(used.has(t))return false;used.add(t);
  }
  return true;
}
let sets=0,rectangles=0,packings=0;
function check(a) {
  const s=pairSites(a), d=new Map();
  for(const x of a) for(const y of a) if(x!==y)d.set(x-y,[x,y]);
  const shifts=new Set();for(const x of s)for(const y of s)if(x!==y)shifts.add(x-y);
  const bases=new Map();
  for(const t of shifts) bases.set(t,[...s].filter(x=>s.has(x+t)));
  for(const [h,axis] of d) for(const t of shifts){
    const active=bases.get(h).filter(x=>s.has(x+t)&&s.has(x+h+t));
    if(d.has(t)){
      if(active.length!==1 || active[0]!==axis[1]+d.get(t)[1])throw Error('true rectangle');
    }else if(active.length)throw Error('mixed rectangle');
    rectangles++;
  }
  for(const t of shifts)if(!d.has(t)){
    const p=bases.get(t), charged=new Set();
    for(const x of p)for(const b of a)charged.add(x+b);
    if(charged.size!==p.length*a.length)throw Error('direct sum');
    for(let k=1;k<=a.length;k++)for(let h=1;h<=8;h++){
      const radius=a[k-1]-a[0];
      for(const start of p){
        const count=p.filter(x=>start<=x&&x<start+h).length;
        if(count*k>h+radius)throw Error('window');
        packings++;
      }
    }
  }
  sets++;
}
for(let a=0;a<=3;a++)for(let b=a+1;b<=10;b++)for(let c=b+1;c<=20;c++)
 for(let d=c+1;d<=25;d++){const v=[a,b,c,d];if(b3(v))check(v);}

console.log({sets,rectangles,packings});
