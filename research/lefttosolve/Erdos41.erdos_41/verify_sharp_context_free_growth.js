// Node 18+. Exact integer tests of the five noncrossing orders, tied boundaries
// and the rank-two six-versus-six obstruction. No external packages.
"use strict";
const O=[0,0,0], axes=[[1,0,0],[0,1,0],[0,0,1]];
const add=(u,v)=>u.map((x,i)=>x+v[i]);
const scale=(u,k)=>u.map(x=>x*k);
const dot=(u,v)=>u.reduce((s,x,i)=>s+x*v[i],0);
const cross=(u,v)=>[u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]];
const zero=u=>u.every(x=>x===0);
const key=u=>u.join(",");
function gcd(a,b){return b?gcd(b,a%b):Math.abs(a);}
function primitive(u){const d=u.reduce(gcd,0)||1;return scale(u,1).map(x=>x/d);}
function insist(c,label){if(!c)throw Error(label);}
function planeNormals(rows){
  const normals=[];
  for(const u of rows)for(const v of [...rows,...axes]){
    const n=primitive(cross(u,v));
    if(!zero(n)&&rows.every(x=>dot(n,x)===0))normals.push(n);
  }
  return normals;
}
function rectangle(u,v){return [[O,add(u,v)],[u,v]];}
function hexagon(u,v){return [[O,add(scale(u,2),v),add(u,scale(v,2))],
  [u,v,scale(add(u,v),2)]];}
function planeTrade(normal,dirs){
  const reps=[];
  for(const v of dirs){
    const kernel=primitive(cross(normal,v));
    if(!zero(kernel)&&reps.every(r=>!zero(cross(kernel,r.kernel)))) reps.push({v,kernel});
  }
  insist(reps.length>=2&&reps.length<=4,"number of directions");
  if(reps.length===2)return rectangle(reps[0].kernel,reps[1].kernel);
  let u=scale(reps[0].kernel,dot(reps[2].v,reps[1].kernel));
  let v=scale(reps[1].kernel,-dot(reps[2].v,reps[0].kernel));
  const g=[...u,...v].reduce(gcd,0);
  u=u.map(x=>x/g);v=v.map(x=>x/g);
  const [left,right]=hexagon(u,v);
  if(reps.length===3)return [left,right];
  const big=2*Math.max(...[...left,...right].flat().map(Math.abs))+2;
  const shift=scale(reps[3].kernel,big);
  return [left.concat(right.map(x=>add(x,shift))),right.concat(left.map(x=>add(x,shift)))];
}
function obtain(type,dirs){
  if(type==="ABBCCA")return planeTrade(dirs[2],dirs);
  const groups={AABBCC:[[0,1,2,3],[4,5]],ABBACC:[[0,1,2,3],[4,5]],
    AABCCB:[[2,3,4],[0,1,5]],ABCCBA:[[1,2,3],[0,4,5]]}[type];
  const [first,second]=groups.map(g=>planeNormals(g.map(i=>dirs[i])));
  for(const u of first)for(const v of second)if(!zero(cross(u,v)))return rectangle(u,v);
  throw Error("no plane pair");
}
function audit(trade,views){
  const [left,right]=trade;
  insist(left.length===right.length&&new Set(trade.flat().map(key)).size===2*left.length,"distinct sites");
  for(const v of views){
    const hist=xs=>xs.map(x=>dot(v,x)).sort((a,b)=>a-b).join("/");
    insist(hist(left)===hist(right),"projection failure");
  }
}
function rankThree(rows){
  return rows.some(u=>rows.some(v=>rows.some(w=>dot(cross(u,v),w)!==0)));
}
function taggedCheck(trade,views){
  const both=trade.flat(), floor=axes.map((_,i)=>Math.min(...both.map(h=>h[i]))-1);
  const values=trade.map(side=>side.map(h=> {
    const z=h.map((x,i)=>x-floor[i]);
    // Fixed digit offsets order the markers, including when periods coincide.
    return views.reduce((s,v,i)=>s+(1n<<BigInt(12*(dot(v,z)+i)+i)),0n);
  }));
  insist(new Set(values.flat()).size===both.length,"actual numeric sites");
  const sum=x=>x.reduce((s,t)=>s+t,0n);
  insist(sum(values[0])===sum(values[1]),"actual integer equality");
}
function run(){
  const patterns=["AABBCC","ABBACC","AABCCB","ABCCBA","ABBCCA"];
  const results={};
  let tied=0,rankThreeTied=0,numeric=0;
  for(const type of patterns){
    const counts={two:0,three:0};
    for(let weight=0;weight<729;++weight){
      let code=weight, pos=[...O];
      const dirs=[];
      for(const letter of type){
        const axis=letter.charCodeAt(0)-65;
        pos=add(pos,scale(axes[axis],1+code%3));code=Math.floor(code/3);dirs.push(pos);
      }
      const trade=obtain(type,dirs);audit(trade,dirs);
      ++counts[trade[0].length===2?"two":"three"];
      if(weight<15){taggedCheck(trade,dirs);++numeric;}
      if(weight<40){
        // Merging consecutive endpoints retains all original boundary views.
        for(let mask=0;mask<32;++mask){
          const kept=dirs.filter((_,i)=>i===5||((mask>>i)&1));
          ++tied;audit(trade,kept);
          if(rankThree(kept)){++rankThreeTied;if(weight<2){taggedCheck(trade,kept);++numeric;}}
        }
      }
    }
    results[type]=counts;
  }
  let six=0;
  for(let a=1;a<=5;++a)for(let b=1;b<=5;++b)for(let c=1;c<=5;++c)for(let d=1;d<=5;++d){
    const directions=[[a,0,0],[a,b,0],[a,b+c,0],[a+d,b+c,0]];
    const trade=planeTrade(axes[2],directions);
    audit(trade,directions);if(trade[0].length===6)++six;
    if(a===1&&b===2&&c===3){taggedCheck(trade,directions);++numeric;}
  }
  return {threeParameterWeightAssignments:patterns.length*729,byPattern:results,
    mergedBoundaryInstances:tied,mergedInstancesOfFullRank:rankThreeTied,
    twoParameterWeightAssignments:625,sixPointTrades:six,actualBigIntEqualities:numeric};
}
console.log(JSON.stringify(run(),null,2));