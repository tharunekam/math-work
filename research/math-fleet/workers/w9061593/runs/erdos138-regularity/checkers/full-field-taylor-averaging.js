"use strict";
const mod=(x,p)=>(x%p+p)%p;
const absres=(x,p)=>{const v=mod(x,p);return Math.min(v,p-v);};
function check(b,s){if(!b)throw Error(s);}
function gaussExact(p){
  let checks=0;
  for(let a=1;a<p;a++)for(let b=0;b<p;b++){
    const values=Array.from({length:p},(_,t)=>mod(a*t*t+b*t,p));
    const histogram=Array(p).fill(0);
    values.forEach(x=>values.forEach(y=>histogram[mod(x-y,p)]++));
    check(histogram[0]===2*p-1 && histogram.slice(1).every(t=>t===p-1),'quadratic orthogonality');
    checks++;
  }return checks;
}
function example(p,coef,seed){
  const [A,B,C,D]=coef,L=2;
  const wide=[Math.floor(p/4),Math.floor(p/8),Math.floor(p/8),Math.floor(p/16)];
  const tight=wide.map(t=>Math.floor(t/4));
  const raw=(x,y,q)=>[mod(q*(A*x*y+B*x+C*y+D),p),mod(q*q*(A*y+B),p),
    mod(q*q*(A*x+C),p),mod(q*q*q*A,p)];
  const inside=(v,r)=>v.every((t,i)=>absres(t,p)<=r[i]);
  function occupied(x,y){return mod(3*x*x+2*y*x+seed*y+11,p)%5===1;}
  let nc=0,nt=0,pointTotal=0,rebasedTotal=0,checkedRebase=0,best=0,retainedByTight=0;
  let genericCenters=0,extraCenterRelations=0,weylTests=0;
  for(let x=0;x<p;x++)for(let y=0;y<p;y++){
    const v0=raw(x,y,1);
    // Test signed low orthogonality relations against the three coefficient functions.
    let generic=v0[0]!==0;
    for(let b=-1;b<=1;b++)for(let c=-1;c<=1;c++)if((b||c)&&mod(b*v0[1]+c*v0[2],p)===0)generic=false;
    if(generic)genericCenters++;else extraCenterRelations++;
    if((x*17+y*11)%173===0){
      for(const coeff of [[0,0,0,1],[1,1,-1,0],[0,1,-1,1]]){
        const vals=[coeff[0]*v0[0],coeff[1]*v0[1]+coeff[2]*v0[2],coeff[3]*v0[3]].map(t=>mod(t,p));
        if(!vals.some(Boolean))continue;
        let re=0,im=0;
        for(let q=0;q<p;q++){const ph=2*Math.PI*mod(vals[0]*q+vals[1]*q*q+vals[2]*q*q*q,p)/p;
          re+=Math.cos(ph);im+=Math.sin(ph);}
        check(Math.hypot(re,im)/p<=2*p**(-0.25)+1e-12,'complete Weyl estimate');weylTests++;
      }
    }
    for(let q=1;q<p;q++){
      const terms=[mod(q*v0[0],p),mod(q*q*v0[1],p),mod(q*q*v0[2],p),mod(q*q*q*v0[3],p)];
      if(inside(terms,wide)){
        nc++;let targets=0;
        for(let i=0;i<L;i++)for(let j=0;j<L;j++){
          targets+=Number(occupied(mod(x+i*q,p),mod(y+j*q,p)));
          check(mod(terms[0]+i*terms[1]+j*terms[2]+i*j*terms[3],p)===
            raw(mod(x+i*q,p),mod(y+j*q,p),q)[0],'physical Taylor identity');
        }
        pointTotal+=targets;best=Math.max(best,targets);
      }
      if(inside(terms,tight)){
        nt++;if(occupied(x,y))retainedByTight+=L*L;
        for(let i=0;i<L;i++)for(let j=0;j<L;j++){
          check(inside(raw(mod(x-i*q,p),mod(y-j*q,p),q),wide),'graded tight-to-wide rebase');checkedRebase++;
        }
      }
      if(occupied(x,y)){
        for(let i=0;i<L;i++)for(let j=0;j<L;j++){
          const center=[mod(terms[0]-i*terms[1]-j*terms[2]+i*j*terms[3],p),
            mod(terms[1]-j*terms[3],p),mod(terms[2]-i*terms[3],p),terms[3]];
          if(inside(center,wide))rebasedTotal++;
        }
      }
    }
  }
  check(rebasedTotal===pointTotal && retainedByTight>0 && pointTotal>=retainedByTight,'density double count');
  return {p,coefficients:coef,nonzeroWideBoxes:nc,nonzeroTightAnchors:nt,certifiedRebasings:checkedRebase,
    markedIncidences:pointTotal,lowerBoundFromMarkedTightAnchors:retainedByTight,bestMarkedCorners:best,
    genericCenters,exceptionalCenters:extraCenterRelations,nonconstantWeylSums:weylTests};
}
const receipt={completeQuadraticCharacterIdentities:[11,17,31].reduce((t,p)=>t+gaussExact(p),0),
  models:[example(127,[1,3,-2,4],5),example(131,[2,-1,1,2],11)],allChecksPassed:true};
if(typeof module!=='undefined')console.log(JSON.stringify(receipt,null,2));
