"use strict";
const R=16889935468;
const mod=(x,p)=>(x%p+p)%p;
function inv(x,p){let z=1;for(let a=mod(x,p),n=p-2;n;n=Math.floor(n/2),a=a*a%p)if(n%2)z=z*a%p;return z;}
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a;}
const shapes=["t","t2","tOverJ","t2OverJ","tMinus1OverJ","cyclotomicOverJ","eta","balancedEta"];
function setup(h){
  const groups=[];
  for(let p=7;groups.length<36;p+=2){
    let isPrime=true;for(let i=2;i*i<=p;i++)if(p%i===0){isPrime=false;break;}
    if(!isPrime||R%p===0||h%p===0||(R-h**3)%p===0||2566%p===0)continue;
    const roots=[];for(let e=0;e<p;e++)if(mod(e**3-R,p)===0)roots.push(e);
    if(!roots.length)continue;
    const j=h===57?29815*inv(171,p):2497*inv(868,p);
    if(j%p===0)continue;
    const sq=new Uint8Array(p);for(let v=0;v<p;v++)sq[v*v%p]=1;
    const inverses=Array.from({length:p},(_,n)=>n?inv(n,p):0);
    for(const e of roots){
      const t=e*inv(h,p)%p;
      const values=[t,t*t%p,t*inv(j,p)%p,t*t%p*inv(j,p)%p,
           mod((t-1)*inv(j,p),p),mod((t*t+t+1)*inv(j,p),p),e,e*inv(2566,p)%p];
      const table=new Uint8Array(p*p);for(let f=0;f<p;f++)for(let g=0;g<p;g++){
        if(!g){table[f*p+g]=1;continue;}
        const u=f*inverses[g]%p;
        table[f*p+g]=sq[mod((t*(u*u%p*u%p)-1)*(t-1),p)];
      }
      groups.push({p,e,values,table});
    }
  }
  return groups;
}
function runSearch(h,B,groups){
  const known=[8,1,-4,4],results=[];
  const vals=[];for(let a=-B;a<=B;a++)for(let b=-B;b<=B;b++)vals.push([a,b,gcd(a,b)]);
  for(let sid=0;sid<shapes.length;sid++){
    const g=groups.map(x=>{
      const s=x.values[sid];
      const linear=Int16Array.from(vals,v=>mod(v[0]+v[1]*s,x.p));
      return {...x,s,linear};
    });
    const hits=[];let fractionalTried=0,quadraticTried=0;
    for(let den=0;den<vals.length;den++){
      const [c,d,gcdCD]=vals[den];if(d<0||(d===0&&c<=0))continue;
      const offsets=g.map(x=>x.linear[den]);
      for(let num=0;num<vals.length;num++){
        const [a,b,gcdAB]=vals[num];if(a*d===b*c||gcd(gcdCD,gcdAB)!==1)continue;
        fractionalTried++;
        let ok=true;for(let j=0;j<g.length;j++){const x=g[j];if(!x.table[x.linear[num]*x.p+offsets[j]]){ok=false;break;}}
        if(ok)hits.push(["fractional",a,b,c,d]);
      }
    }
    for(let d=1;d<=B;d++)for(let c=-B;c<=B;c++){
      const gcdCD=gcd(c,d),off=g.map(x=>mod(c*x.s*x.s,x.p)),den=g.map(x=>d%x.p);
      for(let num=0;num<vals.length;num++){
        const [a,b,gcdAB]=vals[num];if((b===0&&c===0)||gcd(gcdAB,gcdCD)!==1)continue;
        quadraticTried++;
        let ok=true;for(let j=0;j<g.length;j++){const x=g[j];let f=x.linear[num]+off[j];if(f>=x.p)f-=x.p;
          if(!x.table[f*x.p+den[j]]){ok=false;break;}}
        if(ok)hits.push(["quadratic",a,b,c,d]);
      }
    }
    results.push({shape:shapes[sid],fractionalTried,quadraticTried,hits});
  }
  if(!results[0].hits.some(x=>x.slice(1).join(",")===known.join(",")))throw Error("missed 2Q control");
  return {h,B,primes:[...new Set(groups.map(x=>x.p))],results};
}

function geometricControl(){
 const p=5,sq=new Uint8Array(p);
 for(let y=0;y<p;y++)sq[(y*y)%p]++;
 const quartics=[-1,1].map(sign=>{
   let affine=0;for(let u=0;u<p;u++)affine+=sq[mod(-3*(u+2*sign)*(u**3-3*u+1),p)];
   const infinity=sq[mod(-3,p)];
   return {sign,points:affine+infinity,trace:p+1-affine-infinity};
 });
 let e0=1;for(let u=0;u<p;u++)e0+=sq[(u**3+1)%p];
 if(quartics[0].points!==3||quartics[1].points!==9||e0!==6)throw Error("reduction at 5");
 const confirmedJ=[[57n,29815n,171n],[868n,2497n,868n]];
 for(const [h,n,d] of confirmedJ)if((BigInt(R)-h**3n)*d**2n!==3n*h**3n*n**2n)throw Error("specialization");
 return {quarticsAtFive:quartics,jZeroPointsAtFive:e0,jValues:confirmedJ.map(t=>t.map(String))};
}

const output=[57,868].map(h=>runSearch(h,22,setup(h)));
for(const r of output){
 for(const v of r.results){
  const expected=v.shape==="t"?[["fractional",8,1,-4,4]]:[];
  if(JSON.stringify(v.hits)!==JSON.stringify(expected))throw Error("untreated candidate");
 }
}
console.log(JSON.stringify({functionField:geometricControl(),specializations:output},null,2));
