function check(v,msg){if(!v)throw Error(msg);}
const mod=(x,n)=>(x%n+n)%n;
function group(n){
  const half=(n-1)/2,bad=new Set();
  for(let x=0;x<n;x++)for(let h=1;h<n;h++)for(let d=1;d<n;d++){
    const g=mod(-2*x-h-d,n);
    if(!g)continue;
    let mask=0;
    for(let i=0;i<8;i++)mask|=1<<mod(x+((i&1)?h:0)+((i&2)?d:0)+((i&4)?g:0),n);
    bad.add(mask);
  }
  const words=[...bad];let passed=0,max=0;
  for(let sub=0;sub<(1<<(half+1));sub++){
    let mask=0,S=[];
    for(let x=0;x<n;x++)if(sub&(1<<Math.min(x,n-x))){mask|=1<<x;S.push(x);}
    const r=new Set();let pair=false;
    for(let a=0;a<S.length;a++)for(let b=a;b<S.length;b++){
      const t=mod(S[a]+S[b],n);
      if(!t)continue;
      if(r.has(t))pair=true;
      r.add(t);
    }
    check(pair===words.some(w=>(w&mask)===w),'centered cube iff nonzero pair collision');
    if(!pair){
      check(S.length*S.length<=2*n-2+Number(!!(sub&1)),'sharp pair count');
      max=Math.max(max,S.length);
    }
    passed++;
  }
  return {order:n,subsets:passed,maximum:max};
}
function hyperbola(p){
  const points=[];
  for(let x=1;x<p;x++)for(let y=1;y<p;y++)if(x*y%p===1)points.push([x,y]);
  const hist=new Map();
  for(const a of points)for(const b of points)if(a!==b){
    const h=mod(b[0]-a[0],p)+p*mod(b[1]-a[1],p);hist.set(h,(hist.get(h)||0)+1);
  }
  const cap=Math.max(...hist.values());
  check(cap<=2,'hyperbola translated intersections');
  return {p,points:points.length,maximum_fiber:cap};
}
console.log(JSON.stringify({central:Array.from({length:12},(_,i)=>group(3+2*i)),hyperbolas:[3,5,7,11,13,17,19,23,29,31,37,41].map(hyperbola)},null,2));
