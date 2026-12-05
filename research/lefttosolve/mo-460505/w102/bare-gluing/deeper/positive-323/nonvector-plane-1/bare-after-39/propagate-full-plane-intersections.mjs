import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
export function closeWithFullPlanes(A, signed, initialPlanes, mask, rounds=8) {
  const {plus,minus,axis,rep,neg}=A,N=2187;
  const state=new Int16Array(N).fill(-1),holes=new Uint8Array(N);
  for(const [d,t] of signed){state[d]=t;if(t)holes[rep[t]]=1;}
  const key=(a,b)=>N*Math.min(a,b)+Math.max(a,b);
  const tables=initialPlanes.map(points=>{
    const membership=new Uint8Array(N),byTriple=new Map();for(const x of points)membership[x]=1;
    for(let i=2;i<points.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
      const triple=[points[i],points[j],points[k]];
      for(let m=0;m<3;m++){
        const a=triple[m],b=triple[(m+1)%3],c=triple[(m+2)%3],e=key(minus(b,a),minus(c,a));
        if(!byTriple.has(e))byTriple.set(e,[]);
        byTriple.get(e).push(a);
      }
    }
    return {byTriple,membership};
  });
  function assign(d,t){
    if(t===d||t===neg[d])return 'degenerate ternary triple';
    if(t&&state[rep[t]]===0||!t&&holes[d])return 'hole required short and nonshort';
    const sides=[d,rep[plus(d,t)],rep[minus(d,t)]];
    for(const e of sides){
      const k=N*e+t;if(state[e]>=0&&state[e]!==t)return 'signed direction already differs';
      if(mask[k>>3]>>(k&7)&1)return 'certified forbidden signed cell';
    }
    for(const e of sides)state[e]=t;if(t)holes[rep[t]]=1;
    return null;
  }
  const deductions=[],statistics=[];
  for(let round=0;round<rounds;round++){
    const known=[],seenClouds=new Set();for(let d=1;d<N;d++)if(state[d]>=0)known.push(d,neg[d]);
    known.sort((a,b)=>a-b);let examined=0,matched=0,newSigns=0;
    for(let ai=1;ai<known.length;ai++)for(let bi=0;bi<ai;bi++){
      const a=known[ai],b=known[bi],seed=[0,a,b],P=seed.slice(),seen=new Set(P);
      for(let i=1;i<P.length&&P.length<28;i++)for(let j=0;j<i&&P.length<28;j++){
        const x=P[i],y=P[j],t=state[axis(x,y)];if(t<0)continue;
        const z=minus(t,plus(x,y));if(!seen.has(z)){seen.add(z);P.push(z);}
      }
      if(P.length===28)return {deductions,statistics,terminal:{kind:'capacity',seed,points:P}};
      if(P.length<4)continue;
      const shape=P.slice().sort((a,b)=>a-b).join();if(seenClouds.has(shape))continue;seenClouds.add(shape);examined++;
      for(let m=0;m<tables.length;m++){
        const {byTriple,membership}=tables[m],tried=new Set();
        for(let i=2;i<P.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
          const x=P[k],ds=key(minus(P[i],x),minus(P[j],x));
          for(const u of byTriple.get(ds)||[]){
            const shift=minus(x,u);if(tried.has(shift))continue;tried.add(shift);
            const I=P.filter(y=>membership[minus(y,shift)]);
            if(I.length<3||I.length===P.length)continue;
            const outside=P.find(y=>!membership[minus(y,shift)]);
            const rec={seed,plane:m,shift,intersection:I,outside};
            if(I.length>=4)return {deductions,statistics,terminal:{kind:'intersection-at-least-four',...rec}};
            matched++;
            const d=axis(I[0],I[1]),t=plus(I[0],plus(I[1],I[2]));
            if(state[d]===t)continue;
            const conflict=assign(d,t);
            if(conflict)return {deductions,statistics,terminal:{kind:'incompatible-common-line',...rec,d,t,conflict}};
            deductions.push({...rec,d,t});newSigns++;
          }
        }
      }
    }
    statistics.push({round,examined,matched,newSigns});
    if(!newSigns)break;
  }
  return {deductions,statistics,terminal:null,signed:Array.from(state).map((t,d)=>[d,t]).filter(p=>p[1]>=0)};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [census,period]=process.argv.slice(2),c=prepare(),model=JSON.parse(readFileSync(census)).survivors.find(r=>r.period===Number(period));
  if(!model)throw Error('Expected CENSUS PERIOD');
  const signs=[...c.initial,[model.period,0]],mask=Buffer.from(c.absolute);
  for(const d of [148,1266,1297]){const k=d*2187+1834;mask[k>>3]|=1<<(k&7);}
  console.log(JSON.stringify(closeWithFullPlanes(c.A,signs,[c.fragments[0][1],model.points],mask)));
}
