'use strict';
function fourFreshSupports(data,bankBuild,critical,max) {
 const {K,P,r,chart}=data,key=f=>f.map(v=>v.join(',')).join('/'),bank=bankBuild(data,K,P,p=>!p.f.length),v=critical(bank,P);
 const generic=max(v.edge,v.known),supports=new Map();if(generic>=17)throw Error('large generic case');
 function insert(f,clean){f=P.normalize(f);if(f.length<2)return;
  if(clean){f=P.quot(f,P.gcd(f,P.derivative(f)));for(const b of chart.ban){if(f.length<2)return;const g=P.gcd(f,b);if(g.length>1)f=P.quot(f,g);}}
  if(f.length>1)supports.set(key(f),f);
 }
 for(const a of r.pool)if(a.f.length)insert(a.f,false);v.tests.forEach(f=>insert(f,true));
 return {generic,positions:bank.all.length,tests:v.tests.length,supports:[...supports.values()],anchors:bank.all.slice(0,6)};
}
function evalFourFreshSupports(data,S,order,gap,model,modChart,limit,start=0,stop=S.supports.length) {
 const {K,r}=data,{O,sub,mul}=K,mods=new Map(),primes=[1009,2017,2521,2857,3361,3697,4159,4201,6553,8737],out={start,stop,max:0,fields:{},open:[]};
 function chart(p){if(!mods.has(p))mods.set(p,(p-1)%order?null:modChart(model(order,gap,p)));return mods.get(p);}
 function keyAt(v,f){const n=f.length-1;if(v.length>3)throw Error('unexpected coordinate degree');let R=[v[0]||O,v[1]||O,v[2]||O];
  for(let j=2;j>=n;j--){const h=R[j];R=R.slice(0,j).map(z=>mul(z,f[n]));for(let i=0;i<n;i++)R[j-n+i]=sub(R[j-n+i],mul(h,f[i]));}
  return R.map(a=>a.join(',')).join('/');
 }
 for(let si=start;si<stop;si++){
  const f=S.supports[si],sites=new Map(),ordered=[];
  function site(x,y,cond){const key=keyAt(x,f)+':'+keyAt(y,f);if(!sites.has(key)){const v={x,y,conds:[]};sites.set(key,v);ordered.push(v);}sites.get(key).conds.push(cond);}
  S.anchors.forEach(v=>site(v[0],v[1],[]));if(ordered.length!==6)throw Error('mandatory points coincide on clean support');
  site([],[],[]);r.pool.forEach(q=>site(q.x,q.y,q.f));let closed=false,last;
  for(const p of primes){const m=chart(p);if(!m)continue;const {A,poly}=m,F=poly(f);if(F.length!==f.length)continue;const factors=A.factor(F);let mx=0,bad=false;
   for(const h of factors){const rem=v=>A.rem(v,h),red=v=>rem(poly(v)),key=a=>a.join(','),k=m.red(K.k);
    const selected=ordered.filter(q=>q.conds.some(t=>!t.length||!red(t).length)),coords=selected.map(q=>[red(q.x),red(q.y)]);
    const palette=r.palette.map(v=>key(red(v))),vals=new Map(),id=a=>{if(!vals.has(a))vals.set(a,vals.size);return vals.get(a);};
    if(new Set(palette).size!==r.palette.length||palette.includes('')){bad=true;break;}const known=new Set(palette.map(id));
    function diff(a,b){return A.trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>A.mod((a[i]||0)-(b[i]||0))));}
    function sq(a){if(!a.length)return [];const v=Array(2*a.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<a.length;j++)v[i+j]=A.mod(v[i+j]+a[i]*a[j]);return v;}
    const edge=coords.map((a,i)=>coords.slice(0,i).map(b=>{const x=sq(diff(a[0],b[0])),y=sq(diff(a[1],b[1]));return id(key(rem(Array.from({length:Math.max(x.length,y.length)},(_,i)=>A.mod((x[i]||0)+k*(y[i]||0))))));}));
    const n=limit(edge,known,17);mx=Math.max(mx,n);last={p,factor:h,sites:coords.length,maximum:n};if(n>=17){bad=true;break;}
   }
   if(!bad){out.fields[p]=(out.fields[p]||0)+1;out.max=Math.max(out.max,mx);closed=true;break;}
  }
  if(!closed)out.open.push({si,support:f.map(z=>z.map(String)),last});
 }
 return out;
}
module.exports={fourFreshSupports,evalFourFreshSupports};
