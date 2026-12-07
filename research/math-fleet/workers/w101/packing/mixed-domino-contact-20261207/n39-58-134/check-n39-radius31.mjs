import {readFileSync} from "node:fs";

function boundedDomains(side,seed,radius,cap){
 const all=(1n<<BigInt(side))-1n,spans=new Map();
 function span(w,x){const key=w*side+x;if(!spans.has(key))spans.set(key,((1n<<BigInt(w))-1n)<<BigInt(x));return spans.get(key)}
 const D=seed.map(([k,x,y])=>{let A=[];for(let rot=0;rot<=1;rot++){const w=k+rot,h=k+1-rot;
   for(let i=Math.max(0,x-radius);i<=Math.min(side-w,x+radius);i++)for(let j=Math.max(0,y-radius);j<=Math.min(side-h,y+radius);j++)A.push([i,j,w,h,span(w,i)]);}return A});
 let nodes=0,rounds=0,limited=false,rootStatus=null;
 function propagate(raw){
  let dom=raw;for(;;){rounds++;
   if(dom.some(q=>!q.length))return null;
   const cover=dom.map(()=>Array(side).fill(0n)),core=[],once=Array(side).fill(0n),multi=Array(side).fill(0n);
   const forced=Array(side).fill(0n);
   for(let t=0;t<dom.length;t++){const options=dom[t];let X=0,Y=0,R=side,T=side;
    const rows=cover[t],k=seed[t][0],starts=[Array(side).fill(0n),Array(side).fill(0n)]; for(const [x,y,w,h,bits]of options){X=Math.max(X,x);Y=Math.max(Y,y);R=Math.min(R,x+w);T=Math.min(T,y+h);starts[w-k][y]|=bits;}
    for(let rot=0;rot<2;rot++)for(let y=0;y<side;y++){let v=starts[rot][y];if(!v)continue;for(let j=y;j<Math.min(side,y+k+1-rot);j++)rows[j]|=v;}
    let bb=R>X?span(R-X,X):0n;core.push([Y,T,bb]);
    for(let j=0;j<side;j++){if(j>=Y&&j<T){if(forced[j]&bb)return null;forced[j]|=bb}
      multi[j]|=once[j]&rows[j];once[j]|=rows[j];}
   }
   if(once.some(x=>x!==all))return null;
   let changed=false;const next=[];
   for(let t=0;t<dom.length;t++){let xmin=side,xmax=-1,ymin=side,ymax=-1;const [cy,ct,cb]=core[t];
    const forbidden=forced.map((v,j)=>j>=cy&&j<ct?v^cb:v);
    for(let j=0;j<side;j++){const uni=cover[t][j]&~multi[j];if(!uni)continue;const left=(uni&-uni).toString(2).length-1,right=uni.toString(2).length-1;
      xmin=Math.min(xmin,left);xmax=Math.max(xmax,right);ymin=Math.min(ymin,j);ymax=j;}
    const heights=[seed[t][0]+1,seed[t][0]], blocked=heights.map(h=>Array.from({length:side-h+1},(_,y)=>{let bits=0n;for(let j=y;j<y+h;j++)bits|=forbidden[j];return bits}));
    const valid=dom[t].filter(([x,y,w,h,bits])=>{if(x>xmin||x+w<=xmax||y>ymin||y+h<=ymax)return false;return !(bits&blocked[w-seed[t][0]][y])});
    if(!valid.length)return null;if(valid.length!==dom[t].length)changed=true;next.push(valid);
   }
   if(!changed)return next;dom=next;
  }
 }
 function search(state){if(++nodes>cap){limited=true;return null;}const dom=propagate(state);if(nodes===1)rootStatus=dom?.map(q=>q.length)??[];if(!dom)return null;
  let t=-1;for(let i=0;i<dom.length;i++)if(dom[i].length>1&&(t<0||dom[i].length<dom[t].length))t=i;
  if(t<0)return dom.map((q,i)=>[seed[i][0],...q[0].slice(0,4)]);
  for(const p of dom[t]){const child=dom.slice();child[t]=[p];const result=search(child);if(result)return result;if(limited)return null}return null;
 }
 const result=search(D);return {nodes,rounds,limited,result,rootStatus,domainCount:D.reduce((n,a)=>n+a.length,0)};
}

const base=new URL("./",import.meta.url);
const source=JSON.parse(readFileSync(new URL("near-134-packed.json",base),"utf8"));
const ref=JSON.parse(readFileSync(new URL("n39-radius31-result.json",base),"utf8"));
const z=boundedDomains(134,source.allTilesIn135.placed,31,1);
if(z.nodes!==1||z.limited||z.result||z.domainCount!==ref.placementsEnumerated||z.rounds!==ref.propagationRounds)throw Error("bounded search disagrees");
const shifted=source.first.map(([k,x,y,w,h],i)=>[k,x+i%3-1,y+i%5-2,w,h]);
const control=boundedDomains(58,shifted,2,10000);
if(!control.result||control.result.length!==14)throw Error("positive control failed");
console.log(JSON.stringify({target:134,radius:31,domains:z.domainCount,rounds:z.rounds,controlTiles:control.result.length}));
