import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
export function verifyPeriodicModel(first, model, signs, rawOriginal, A, mask) {
  const {plus,minus,axis,rep,neg}=A,N=2187;
  function require(ok,message){if(!ok)throw Error(message);}
  const D=new Map(signs);
  require(D.size===signs.length,'repeated signed axis');
  for(const [d,t] of rawOriginal)require(D.get(d)===t,'missing original sign');
  for(const [d,t] of signs){
    require(Number.isInteger(d)&&d>0&&d<N&&d===rep[d]&&Number.isInteger(t)&&t>=0&&t<N,'bad signed cell');
    require(t!==d&&t!==neg[d]&&(!t||D.get(rep[t])!==0),'degenerate line');
    for(const e of [d,rep[plus(d,t)],rep[minus(d,t)]]){
      const k=e*N+t;
      require(!(mask[k>>3]>>(k&7)&1)&&D.get(e)===t,'inconsistent signed orbit');
    }
  }
  const third=(a,b)=>{const t=D.get(axis(a,b));require(t!==undefined,'missing local line');return minus(t,plus(a,b));};
  function local(S){
    const index=new Map(S.map((x,i)=>[x,i]));
    require(index.size===27&&S.length===27,'wrong plane cardinality');
    const T=Array.from({length:27},()=>new Int16Array(27)),lines=new Set();
    for(let i=1;i<27;i++)for(let j=0;j<i;j++){
      const k=index.get(third(S[i],S[j]));
      require(k!==undefined&&k!==i&&k!==j,'open local join');
      T[i][j]=T[j][i]=k;
      lines.add([i,j,k].sort((a,b)=>a-b).join());
    }
    require(lines.size===117,'wrong line count');
    let triples=0;
    for(let i=2;i<27;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++)if(T[i][j]!==k){
      const points=[i,j,k],seen=new Uint8Array(27);for(const x of points)seen[x]=1;
      for(let a=1;a<points.length;a++)for(let b=0;b<a;b++){
        const z=T[points[a]][points[b]];if(!seen[z]){seen[z]=1;points.push(z);}
      }
      require(points.length===27,'proper noncollinear subsystem');
      triples++;
    }
    require(triples===2808,'wrong noncollinear triple count');
    return {pairs:351,lines:lines.size,spanning_noncollinear_triples:triples};
  }
  function translates(S,T,same){
    const fixed=new Set(S),counts={};
    for(let t=0;t<N;t++){
      const intersection=T.map(x=>plus(x,t)).filter(x=>fixed.has(x)),n=intersection.length;
      require(n===0||n===1||n===3||same&&n===27,'invalid plane intersection');
      if(n===3)require(third(intersection[0],intersection[1])===intersection[2],'three-point intersection is not a line');
      counts[n]=(counts[n]||0)+1;
    }
    return counts;
  }
  const P=model.points,d=model.period;
  require(D.get(d)===0&&P.every(x=>P.includes(plus(x,d))),'incorrect short period');
  const results=[local(first),local(P)],H0=translates(first,first,true),H1=translates(P,P,true),H01=translates(first,P,false);
  return {period:d,assigned_directions:D.size,ambient_partial_lines:D.size*(N/3),local_planes:results,
    first_self:H0,second_self:H1,cross_intersections:H01,distinct_complete_translates:N/H0[27]+N/H1[27],ambient_solution:false};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const read=p=>JSON.parse(readFileSync(p));
  const [periodFile,censusFile]=process.argv.slice(2);
  if(!periodFile||!censusFile)throw Error('Expected PERIOD_WAVE_JSON ALL_PERIOD_DIRECTIONS_JSON');
  const tree=read(periodFile),model=read(censusFile).survivors.find(r=>r.period===tree.period);
  const c=prepare(),mask=Buffer.from(c.absolute);
  for(const d of [148,1266,1297]){const k=d*2187+1834;mask[k>>3]|=1<<(k&7);}
  if(createHash('sha256').update(mask).digest('hex')!=='370956d79fcb8c30f7c86964c9bd7480db8d1466f1de5eea9223f119a24f04ea')throw Error('Wrong 635429 mask');
  if(!model||!tree.candidates.length)throw Error('Missing local construction');
  console.log(JSON.stringify(tree.candidates.map(cand=>verifyPeriodicModel(c.fragments[0][1],model,cand.signs,c.initial,c.A,mask))));
}
