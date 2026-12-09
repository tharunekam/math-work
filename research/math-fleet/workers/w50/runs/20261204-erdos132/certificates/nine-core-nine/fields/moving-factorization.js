'use strict';
const {pp,old}=require('./moving-124-polynomials.js');
const {primitive,gcd,quotient,mul,add,sub,scale}=pp;
function smallFactors(p){
 p=primitive(p);if(p.length<3)return [p];
 function divisors(x){x=x<0n?-x:x;let r=[];for(let i=1n;i*i<=x;i++)if(x%i===0n){r.push(i);if(i*i!==x)r.push(x/i);}return r;}
 if(!p[0])return [[0n,1n],...smallFactors(p.slice(1))];
 const a0=divisors(p[0]),lead=divisors(p.at(-1));
 function tryFactor(q){const g=gcd(p,q);if(g.length>1&&g.length<p.length)return [...smallFactors(g),...smallFactors(quotient(p,g))];return null;}
 for(const a of lead)for(const b of a0)for(const sign of [1n,-1n]){let r=tryFactor([b*sign,a]);if(r)return r;}
 if(p.length===5){
   const [c0,c1,c2,c3,c4]=p;
   for(const a of lead)for(const k of a0)for(const sign of [1n,-1n]){
     const c=k*sign,d=c4/a,f=c0/c,det=a*f-c*d;
     let middle=[];
     if(det!==0n){
       const N=a*c1-c*c3;if(N%det)continue;middle=[N/det];
     }else{
       const e0=c2-a*f-c*d,Q=(c3*c3-4n*d*a*e0);if(Q<0n)continue;
       let u=0n;
       if(Q){u=1n<<BigInt((Q.toString(2).length+1)>>1);for(;;){let v=(u+Q/u)/2n;if(v>=u)break;u=v;}}
       if(u*u!==Q)continue;
       for(const x of [c3+u,c3-u])if(x%(2n*d)===0n)middle.push(x/(2n*d));
     }
     for(const b of middle){let r=tryFactor([c,b,a]);if(r)return r;}
   }
 }
 if(p.length>5){
    const need=Math.floor((p.length-1)/2)+1;
    function value(x){return p.reduceRight((a,b)=>a*x+b,0n);}
    const choices=[0n,1n,-1n,2n,-2n,3n,-3n,4n,-4n].map(x=>[x,value(x)]).filter(([,v])=>v).map(([x,v])=>[x,divisors(v)]).sort((a,b)=>a[1].length-b[1].length).slice(0,need);
    const xs=choices.map(a=>a[0]),nums=[],dens=[];
    for(let i=0;i<need;i++){let n=[1n],d=1n;for(let j=0;j<need;j++)if(i!==j){n=mul(n,[-xs[j],1n]);d*=xs[i]-xs[j];}nums.push(n);dens.push(d);}
    const D=dens.reduce((a,b)=>a*b,1n),basis=nums.map((v,i)=>scale(v,D/dens[i]));
    function scan(i,v){
      if(i===need){if(v.some(x=>x%D))return null;const t=pp.trim(v.map(x=>x/D));if(t.length<2)return null;return tryFactor(t);}
      for(const h of choices[i][1])for(const s of i?[1n,-1n]:[1n]){const r=scan(i+1,add(v,scale(basis[i],s*h)));if(r)return r;}return null;
    }
    const r=scan(0,[]);if(r)return r;
 }
 return [p];
}
function combineRecord(q){
 const lc=q.at(-1);function frac(a,b){let x=a<0n?-a:a,y=b<0n?-b:b;while(y){[x,y]=[y,x%y];}
    if(b<0n)x=-x;a/=x;b/=x;return b===1n?String(a):String(a)+'/'+String(b);}
 function rem(p){p=p.slice();let d=1n;
   while(p.length>=q.length){const shift=p.length-q.length,u=p.at(-1);p=scale(p,lc);d*=lc;
      for(let j=0;j<q.length;j++)p[j+shift]-=u*q[j];pp.trim(p);}
   return Array.from({length:q.length-1},(_,i)=>frac(p[i]||0n,d));
 }
 return {f:q.map(x=>frac(x,lc)),lengths:old.map(rem)};
}
function exclusions(q){return old.some((a,i)=>gcd(a,q).length===q.length||old.slice(0,i).some(b=>gcd(sub(a,b),q).length===q.length));}
function carriers(results){
 const by=new Map();for(const row of results)for(let s of row.factors)for(const q of smallFactors(s.split(',').map(BigInt)))if(!exclusions(q))by.set(q.join(','),q);
 return [...by.values()].sort((a,b)=>a.length-b.length||a.join(',').localeCompare(b.join(',')));
}
module.exports={smallFactors,combineRecord,exclusions,carriers};
