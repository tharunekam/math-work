import {readFileSync} from "node:fs";
function checkBoundedCells() {
  const div=(a,b)=>b===0?0:Math.floor(a/b);
  const ceil=(a,b)=>div(Math.max(0,a+b-1),b);
  let total=0, reflected=0, unshortened=0, missed=0, invalid=0, stable=0, random=0, seed=2519863;
  function randomNumber(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
  function run(D,unit,j,P,L,width,prev,positions) {
    let d=125*j,charge=j+1;
    const valid=d>0&&P<=L&&139*L<=(L-P)*d&&unit>=1&&unit<=L&&prev.every(n=>n<=P);
    for(const i of positions) {
      const x=Math.floor(i/2),p=i%2;
      let rank=div(Math.max(0,5*D-(12*charge+5*x)),5*charge)+1;rank+=(p+rank)%2;
      const step=(k,v)=>prev[2*Math.min(D,x+charge*k)+(p+k)%2]+ceil(139*v,d*(k+1));
      const finish=v=>ceil(v*d,Math.max(0,d-139));
      const fold=(k,v)=>{for(let t=k-1;t>=0;t--)v=step(t,v);return finish(v);};
      const original=fold(rank,unit);let candidate;
      if(!valid){candidate=original;invalid++;}
      else if(rank<=2*width){candidate=original;unshortened++;}
      else{
        let low=fold(width,1),high=fold(width,L);
        if(low>original||original>high)throw Error("unsound enclosure");
        if(low===high){candidate=low;reflected++;}
        else{candidate=original;missed++;}
        stable++;
      }
      if(candidate!==original)throw Error("incorrect accelerated cell");
      total++;
    }
  }
  for(let D=0;D<=2;D++){
    const n=2*(D+1),positions=Array.from({length:n},(_,i)=>i);
    for(let mask=0;mask<2**n;mask++){
      const row=positions.map(i=>Math.floor(mask/(2**i))%2);
      for(const unit of [0,1,3])for(const j of [0,1,2,4])for(const P of [0,1,3])for(const L of [0,1,3,8])for(const width of [0,1,3])run(D,unit,j,P,L,width,row,positions);
    }
  }
  for(let b=0;b<2500;b++){
    const D=4+randomNumber(160),n=2*(D+1),P=1+randomNumber(255),L=2*P+5,unit=1+randomNumber(20),j=3+randomNumber(18),width=randomNumber(10);
    const row=Array.from({length:n},()=>randomNumber(P+1)),positions=[0,1,randomNumber(n),randomNumber(n),n-1];
    run(D,unit,j,P,L,width,row,positions);random+=positions.length;
  }
  return {total,exhaustive_small_cells:total-random,deterministic_wider_cells:random,candidate_caps_rejected:invalid,original_short_cells:unshortened,enclosures_checked:stable,identical_rounded_endpoints:reflected,different_rounded_endpoints:missed,mismatches:0};
}
const actual=checkBoundedCells();
const expected=JSON.parse(readFileSync(new URL("./fixtures.json",import.meta.url),"utf-8"));
if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error("fixture mismatch");
console.log(JSON.stringify(actual));
