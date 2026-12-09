'use strict';
function audit() {
  const mod=(a,p)=>((a%p)+p)%p;
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const pop=x=>{let s=0;for(;x;x&=x-1)s++;return s;};
  const out={families:0,joint_subsets:0,crt_intersections:0,boundary_checks:0,brackets:0,all_eliminated_checks:0,quotient_checks:0,failures:0};
  function ok(v){if(!v)throw Error(JSON.stringify(out));}
  for(const P of [[2,3,5],[2,3,5,7],[2,3,5,7,11]])for(const k of [1,3,5,7])for(const c of [1,6,35,77])for(const b of [-29,0,43]){
    const free=P.filter(p=>c%p), R=free.reduce((a,p)=>a*p,1), T=37+k*3, start=b-9;
    const range=(a,N)=>Array.from({length:N},(_,i)=>a+i);
    let globalFail=0,localFail=0, signedGlobal=0,signedLocal=0;
    const survives=(t,i)=>P.every(p=>mod(b+c*t+i,p)!==0);
    for(const t of range(0,R))if(range(1,k).every(i=>!survives(t,i)))globalFail++;
    for(const t of range(start,T))if(range(1,k).every(i=>!survives(t,i)))localFail++;
    for(let mask=0;mask<1<<k;mask++){
      const J=range(1,k).filter(i=>mask>>(i-1)&1), sign=pop(mask)%2?-1:1;
      const gg=range(0,R).filter(t=>J.every(i=>survives(t,i))).length;
      const ll=range(start,T).filter(t=>J.every(i=>survives(t,i))).length;
      signedGlobal+=sign*gg;signedLocal+=sign*ll;out.joint_subsets++;
      if(P.some(p=>c%p===0&&J.some(i=>mod(b+i,p)===0))){ok(gg===0&&ll===0);continue;}
      const bad=free.map(p=>new Set(range(0,p).filter(t=>J.some(i=>mod(b+c*t+i,p)===0))));
      const E=Array(free.length+1).fill(0),L=E.slice(),Q=E.slice();
      for(let U=0;U<1<<free.length;U++){
        const ix=range(0,free.length).filter(i=>U>>i&1),j=ix.length;
        const m=ix.reduce((a,i)=>a*free[i],1),v=ix.reduce((a,i)=>a*bad[i].size,1);
        const actual=range(start,T).filter(t=>ix.every(i=>bad[i].has(mod(t,free[i])))).length;
        const full=range(0,m).filter(t=>ix.every(i=>bad[i].has(mod(t,free[i])))).length;
        ok(full===v);out.crt_intersections++;
        ok(Math.abs(actual*m-T*v)<=v*m);out.boundary_checks++;
        E[j]+=v*(R/m);L[j]+=actual;Q[j]+=v;
      }
      for(let h=2;h<=free.length+2;h+=2){
        let e=0,l=0,z=0;for(let j=0;j<=h;j++){e+=(j%2?-1:1)*(E[j]||0);l+=(j%2?-1:1)*(L[j]||0);if(j)z+=Q[j]||0;}
        const gap=E[h]||0,localGap=L[h]||0;
        ok(e-gap<=gg&&gg<=e&&l-localGap<=ll&&ll<=l);
        ok(Math.abs(ll*R-gg*T)<=gap*T+z*R);out.brackets++;
      }
    }
    ok(globalFail===signedGlobal&&localFail===signedLocal);out.all_eliminated_checks++;out.families++;
  }
  for(const a of [-123,-1,0,79])for(let B=1;B<=30;B++)for(let d=1;d<=23;d++)for(let t=-7;t<=9;t++){
    const g=gcd(B,d),D=d/g,r=mod(t,D),u=(t-r)/D;
    ok(Math.floor((a+B*t)/d)===Math.floor((a+B*r)/d)+(B/g)*u);out.quotient_checks++;
  }
  return out;
}
const a=JSON.stringify(audit()),b=JSON.stringify(audit());if(a!==b)throw Error('replay mismatch');console.log(a);
