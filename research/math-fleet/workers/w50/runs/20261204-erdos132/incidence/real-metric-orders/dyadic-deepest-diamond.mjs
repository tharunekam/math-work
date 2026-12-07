function arithmetic(rad=0n){
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b){const r=a%b;a=b;b=r}return a}
 function q(a,b=0n,d=1n){a=BigInt(a);b=BigInt(b);d=BigInt(d);if(d===0n)throw Error('zero denominator');if(!rad)b=0n;const g=gcd(gcd(a,b),d)*(d<0n?-1n:1n);return [a/g,b/g,d/g]}
 const n=x=>Array.isArray(x)?x:q(x);
 const add=(x,y)=>{const [a,b,c]=n(x),[d,e,f]=n(y);return q(a*f+c*d,b*f+c*e,c*f)};
 const neg=x=>{const[a,b,c]=n(x);return q(-a,-b,c)};
 const sub=(x,y)=>add(x,neg(y));
 const mul=(x,y)=>{const [a,b,c]=n(x),[d,e,f]=n(y);return q(a*d+rad*b*e,a*e+b*d,c*f)};
 const div=(x,y)=>{const [a,b,c]=n(y);return mul(x,q(c*a,-c*b,a*a-rad*b*b))};
 const eq=(x,y)=>{const [a,b]=sub(x,y);return a===0n&&b===0n};
 const sign=x=>{const [a,b]=n(x);if(!b)return Math.sign(Number(a));if(!a)return Math.sign(Number(b));if((a>0n)===(b>0n))return a>0n?1:-1;return (a>0n?1:-1)*Math.sign(Number(a*a-rad*b*b))};
 const show=x=>{const [a,b,c]=n(x);return b?'('+a.toString()+'+'+b.toString()+'sqrt('+rad.toString()+'))/'+c.toString():c===1n?a.toString():a.toString()+'/'+c.toString()};
 return {q,add,sub,mul,div,eq,sign,show,rad};
}
function equilateralTransversals() {
 const F=arithmetic(3n),{q,add,sub,mul,div,eq,sign,show}=F;
 const square=x=>mul(x,x),dist=(a,b)=>add(square(sub(a[0],b[0])),square(sub(a[1],b[1])));
 const norm=x=>add(square(x[0]),square(x[1])),base=[[q(0),q(0)],[q(1),q(0)],[q(1,0,2),q(0,1,2)]];
 function observers(pins,pal){
   const [a,b,c]=pins;const u=b.map((x,i)=>mul(2,sub(x,a[i]))),v=c.map((x,i)=>mul(2,sub(x,a[i]))),det=sub(mul(u[0],v[1]),mul(u[1],v[0]));
   if(eq(det,0))throw Error('collinear pins');
   const list=[];
   for(const e of pal)for(const f of pal)for(const g of pal){
     const h=add(sub(norm(b),norm(a)),sub(e,f)),j=add(sub(norm(c),norm(a)),sub(e,g));
     const x=[div(sub(mul(h,v[1]),mul(u[1],j)),det),div(sub(mul(u[0],j),mul(h,v[0])),det)];
     if(!eq(dist(x,a),e))continue;
     if(!eq(dist(x,b),f)||!eq(dist(x,c),g))throw Error('observer mismatch');list.push(x)
   }return list
 }
 const report=[];
 for(const t of [q(1,0,3),q(3),q(2,-1),q(2,1)]){
   const pal=[q(1),t],opts=observers(base,pal),large=new Map();let tested=0;
   for(const z of opts){
     const pins=[...base,z],extra=pins.map((p,i)=>observers(pins.filter((_,j)=>j!==i),pal).map(a=>({a,D:dist(a,p)})).filter(o=>pal.every(e=>sign(sub(o.D,e))>0)));
     function dfs(i,chosen,D){
       if(i===4){tested++;const n=4+chosen.length,E=n*(n-1)/2-chosen.length;
         if(E>2*n){const count=large.get(show(D))||{};count[n]=(count[n]||0)+1;large.set(show(D),count)}return}
       dfs(i+1,chosen,D);for(const o of extra[i])if((D===null||eq(o.D,D))&&chosen.every(p=>pal.some(e=>eq(dist(o.a,p),e))))dfs(i+1,[...chosen,o.a],o.D)
     }
     dfs(0,[],null);
   }
   report.push({otherSquaredLength:show(t),fourthSites:opts.length,compatibleChoices:tested,richDiameterSq:Object.fromEntries(large)})
 }return report
}
function threePaletteAudit(){
 const F=arithmetic(3n),{q,add,sub,mul,eq,sign,show}=F;
 const square=x=>mul(x,x),abs=x=>sign(x)<0?sub(0,x):x;
 const rows=[];
 for(const palette of [[q(1),q(3),q(4)],[q(1),q(2,1),q(4,2)]]){
   const maxima=new Map();let visited=0;
   for(const m of palette){const allowed=palette.filter(d=>sign(sub(m,d))>=0),pool=[];
     for(const e of allowed)for(const f of allowed){const u=add(sub(e,f),m),v=sub(mul(4,mul(m,e)),square(u));
       if(sign(v)<0)continue;pool.push([u,v]);if(sign(v)>0)pool.push([u,sub(0,v)])
     }
     const match=(a,b,d)=>{const h=sub(add(square(sub(a[0],b[0])),add(abs(a[1]),abs(b[1]))),mul(4,mul(m,d))),prod=mul(a[1],b[1]);return sign(h)===sign(prod)&&eq(square(h),mul(4,abs(prod)))};
     const code=(a,b)=>allowed.findIndex(d=>match(a,b,d));
     function visit(chosen,available,counts){
       visited++;const s=chosen.length,rec=maxima.get(s)||[0,0,0];counts.forEach((n,i)=>rec[i]=Math.max(rec[i],n));maxima.set(s,rec);
       for(let i=0;i<available.length;i++){const x=available[i],cs=counts.slice();
         for(const v of chosen){const j=code(x,v);if(j<0)throw Error('missing compatibility');cs[j]++}
         visit([...chosen,x],available.slice(i+1).filter(w=>code(w,x)>=0),cs)
       }
     }
     const c=palette.map(x=>Number(eq(x,m)));visit([[q(0),q(0)],[mul(2,m),q(0)]],pool,c);
   }
   const fixed=palette.map((x,i)=>[x,i]).filter(([_,i])=>[...maxima].every(([s,r])=>r[i]<=s)).map(([x])=>show(x));
   rows.push({squaredPalette:palette.map(show),anchoredSubsets:visited,maximumFrequenciesBySize:Object.fromEntries([...maxima].sort((a,b)=>a[0]-b[0])),universallySparse:fixed});
 }
 return rows
}
console.log(JSON.stringify({transversals:equilateralTransversals(),parentPalettes:threePaletteAudit()},null,2));
