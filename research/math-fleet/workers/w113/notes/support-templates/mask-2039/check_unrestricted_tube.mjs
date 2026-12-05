import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";

function verify(guard) {
  const check=(x,m)=>{if(!x)throw Error(m)}, mask=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)].map(m=>+m[2]);
  const groups=[[0,6,9],[2],[4],[1,7,10],[5,8]], missing=[],added=[], edges=(i,j)=>(mask[i]>>j)&1;
  for(let k=0;k<5;k++)for(let l=k;l<5;l++)for(const a of groups[k])for(const b of groups[l]){
    if(k===l&&a>=b)continue;const orig=edges(a,b),cyc=(l-k===1||l-k===4)?1:0;
    if(orig<cyc)missing.push([a,b]);if(orig>cyc)added.push([a,b]);
  }
  check(JSON.stringify(missing)===JSON.stringify([[6,8],[9,5],[7,5],[10,8]])&&JSON.stringify(added)===JSON.stringify([[6,7],[9,10]]),"physical edge corrections");
  const mod=i=>(i+5)%5, selectors=[];
  for(let i=0;i<5;i++)for(const k of [-2,2]){
    const x=Array(5).fill(0);x[mod(i-1)]=x[mod(i+1)]=2;x[mod(i+k)]=1;
    const full=x.map((v,j)=>v===2?j:-1).filter(i=>i>=0),pivot=x.indexOf(1),complement=x.map((v,j)=>v===0?j:-1).filter(i=>i>=0);
    check(Math.min(mod(full[0]-full[1]),mod(full[1]-full[0]))===2,"non-independent full pair");
    check(Math.min(mod(complement[0]-complement[1]),mod(complement[1]-complement[0]))===2,"complement pair is not independent");
    const fullNeighbor=full.filter(j=>mod(j-pivot)===1||mod(j-pivot)===4);
    check(fullNeighbor.length===1,"selector has wrong occupied edge");
    selectors.push({i,full,pivot,fullNeighbor:fullNeighbor[0],x});
  }
  for(let i=0;i<5;i++) {
    const rows=selectors.filter(s=>s.i===i);check(rows.length===2&&rows[0].fullNeighbor!==rows[1].fullNeighbor,"paired pivot identity");
  }
  function count(k,l) {
    let both=0,pivot=0;for(const {x} of selectors){if(x[k]*x[l]===4)both++;if(x[k]*x[l]===2)pivot++}
    return {both,pivot};
  }
  const chord=count(0,3),AE=count(0,4),DE=count(3,4);
  check(chord.both===2&&chord.pivot===2&&AE.both===0&&AE.pivot===2&&DE.both===0&&DE.pivot===2,"wrong coverage multiplicities");
  // At |q_i-1/5| <= 1/100, residual numerator is [8,12] and denominator [19,21] at scale 100.
  check(8*2*105===8*10*21&&31*10*19===95*(2*19+2*12),"coefficient bounds");
  check(152*105*31===651*8*95&&608*105*31===651*4*8*95,"tube factors");
  return {groups,added,missing,selectors:selectors.map(({x,...a})=>a),chord,AE,DE,nearUniformGroupRadius:"1/100",
    chordCoefficientUpper:"31/95",missingCoefficientLower:"8/105",uniformTwinSumSlope:"152/651",splitTwinMinimumSlope:"608/651"};
}

const source=readFileSync(new URL("../../c00-sharpness/C00PrimitiveGuard.lean",import.meta.url),"utf8");
if(createHash("sha256").update(source).digest("hex")!=="680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b")throw Error("original guard digest");
console.log(JSON.stringify(verify(source),null,2));
