'use strict';

// Cross states 0,1,2 mean R->M, M->R, and both. In each mixed triple,
// vertices 0,1 are the same-class pair named to make their arc 0->1.
// Vertex 2 has the other class. Mask bits 0,1,2 are the edges from
// pair sites 01,02,12 up to the triple. Table entries are [mask,sixths].
const P=[49,13,120],Z=182;
const tables=[
  [ [[6,6]], [[4,2],[6,4]], [[6,6]],
    [[2,6]], [[2,6]],        [[5,6]],
    [[6,6]], [[2,3],[4,3]], [[5,6]] ],
  [ [[2,6]], [[4,6]], [[5,6]],
    [[2,6]], [[6,6]], [[6,6]],
    [[2,6]], [[6,6]], [[5,6]] ]
];
const pairs=[[0,1],[0,2],[1,2]];
const has=(s,k)=>!!(s&(1<<k));
const gcd=(a,b)=>b?gcd(b,a%b):a;
const ratio=(a,b)=>{const d=gcd(a,b);return (a/d)+'/'+(b/d);};
function ensure(x,reason){if(!x)throw new Error(reason);}
function legal(arcs,mask){
  for(let i=0;i<3;i++){
    const [j,k]=[0,1,2].filter(h=>h!==i);
    const u=pairs.findIndex(p=>p.includes(i)&&p.includes(j));
    const v=pairs.findIndex(p=>p.includes(i)&&p.includes(k));
    if(arcs[i][j]&&arcs[i][k]&&has(mask,u)&&has(mask,v))return false;
  }
  return true;
}
function arcMatrix(codes){
  const a=Array.from({length:3},()=>Array(3).fill(false));
  codes.forEach((s,i)=>{const [v,w]=pairs[i];a[v][w]=s!==1;a[w][v]=s!==0;});
  return a;
}
// Enumerate the same-class tournament rule as a separate check. Conditional
// on 0->1, draw the other arcs fairly, then take a uniform largest legal mask.
let fairNumerator=0;
for(let a=0;a<2;a++)for(let b=0;b<2;b++){
  const arcs=arcMatrix([0,a,b]),allowed=[0,1,2,3,4,5,6,7].filter(s=>legal(arcs,s));
  const size=s=>[0,1,2].filter(k=>has(s,k)).length;
  const maxSize=Math.max(...allowed.map(size)),maxima=allowed.filter(s=>size(s)===maxSize);
  ensure(2%maxima.length===0,'same-type support count');
  fairNumerator+=2*maxima.filter(s=>has(s,0)).length/maxima.length;
}
ensure(fairNumerator===6,'same-type probability 3/4');
const kept=Array.from({length:2},()=>Array.from({length:9},()=>[0,0,0]));
let states=0,masks=0;
for(let g=0;g<2;g++)for(let a=0;a<3;a++)for(let b=0;b<3;b++){
  const rel=s=>g===0||s===2?s:1-s,arcs=arcMatrix([0,rel(a),rel(b)]);
  const row=tables[g][3*a+b];states++;
  ensure(row.reduce((v,x)=>v+x[1],0)===6,'probability total');
  for(const [mask,weight]of row){
    ensure(legal(arcs,mask),'full cube square at singleton');masks++;
    for(let j=0;j<3;j++)if(has(mask,j))kept[g][3*a+b][j]+=weight;
  }
}
const mix=[13,7],scores={};
function record(name,numerator,denominator){
  ensure(20*numerator>=13*denominator,'insufficient expectation: '+name);
  scores[name]=ratio(numerator,denominator);
}
record('singleton_R',13*Z/2+7*(P[0]+P[2]),20*Z);
record('singleton_M',13*(P[1]+P[2])+7*Z/2,20*Z);
for(let g=0;g<2;g++){
  let contribution=0;
  for(let a=0;a<3;a++)for(let b=0;b<3;b++)
    contribution+=P[a]*P[b]*kept[g][3*a+b][0];
  record(g?'pair_MM':'pair_RR',mix[g]*3*6*Z*Z+4*mix[1-g]*contribution,20*4*6*Z*Z);
}
for(let c=0;c<3;c++){
  let numerator=0;
  for(let g=0;g<2;g++)for(let b=0;b<3;b++)
    numerator+=mix[g]*P[b]*(kept[g][3*c+b][1]+kept[g][3*b+c][2]);
  record(['pair_R_to_M','pair_M_to_R','pair_bidirected'][c],numerator,20*2*6*Z);
}
process.stdout.write(JSON.stringify({rootAxes:'13/20',crossStateWeights:P,crossDenominator:Z,
  mixedTripleStates:states,legalMixedChoices:masks,sameClassFixedArc:'3/4',
  limitingConditionalRetentions:scores,kernelChecked:false},null,2)+'\n');
