import assert from 'node:assert/strict';
import {readFileSync,writeFileSync,renameSync,existsSync,mkdirSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
const read=p=>JSON.parse(readFileSync(p)),hash=b=>createHash('sha256').update(b).digest('hex');
const setup=(P,U,record)=>{const n=2187,A=new Int16Array(n*n),neg=new Int16Array(n),sub=new Int16Array(n*n),rep=new Int16Array(n);for(let x=0;x<n;x++)for(let y=0;y<n;y++)A[x*n+y]=3*A[Math.floor(x/3)*n+Math.floor(y/3)]+(x+y)%3;for(let x=0;x<n;x++){neg[x]=A[x*n+x];rep[x]=Math.min(x,neg[x])}for(let x=0;x<n;x++)for(let y=0;y<n;y++)sub[x*n+y]=A[x*n+neg[y]];const D=new Int16Array(n).fill(-1);D[1]=D[2]=0;const enc=v=>v.reduce((k,a)=>3*k+a,0);
for(const [i,j,k] of record.specification){const xs=[[i,0],[j,0],[k,1]].map(([v,sh])=>enc(record.rows[v].concat((record.phases[v]+sh)%3)));const t=A[xs[0]*n+A[xs[1]*n+xs[2]]];for(const x of xs)for(const y of xs)if(x!==y){const d=sub[x*n+y];if(D[d]>=0&&D[d]!==t)throw Error('bad');D[d]=t}}
return {n,A,neg,sub,rep,D}};
const makeSolver=(algebra, root, available, notShort, forbidden, otherRequired={})=>{
  const {n,A,neg,sub,rep,D:bare}=algebra;
  const add=(a,b)=>A[a*n+b],minus=(a,b)=>sub[a*n+b], allowed=new Uint8Array(n);
  [...root,...available].forEach(x=>allowed[x]=1);
  const universe=[...root,...available].sort((a,b)=>a-b);
  const mustNonshort=new Set(notShort);
  for(let d=1;d<n;d++)if(bare[d]>0){mustNonshort.add(rep[d]);mustNonshort.add(rep[bare[d]])}
  const blocked=(d,s)=>forbidden.some(bits=>{const k=rep[d]*n+s;return bits[k>>3]&(1<<(k%8));});
  const additionalBans=new Set([750,778,806].map(x=>x*n+28));
  function compatible(D,d,s,x,y,z){
    if(z===x||z===y)return false;
    const ds=[d,minus(z,x),minus(z,y)];
    for(const u of ds){
      if((D[u]>=0&&D[u]!==s)||blocked(u,s)||additionalBans.has(rep[u]*n+s)||(!s&&mustNonshort.has(rep[u])))return false;
    }
    if(s&&D[rep[s]]===0)return false;
    return true;
  }
  function impose(D,orig,s,x,y,z){
    if(!compatible(D,orig,s,x,y,z))return false;
    for(const u of [orig,minus(z,x),minus(z,y)]){D[u]=s;D[neg[u]]=s;}
    return true;
  }
  function reduce(points,D){
    const S=[...points],inside=new Uint8Array(n);for(const x of S)inside[x]=1;const periods=new Set();
    for(let pass=0;pass<250;pass++){
      const initial=S.length;let changed=false;
      if(S.length>27||S.some(x=>!allowed[x]))return {terminal:'antecedent restrictions on extra points'};
      for(let i=0;i<S.length;i++){
        for(const u of otherRequired[S[i]]||[]){
          if(!allowed[u])return {terminal:'verified conditional point implication leaves domain'};
          if(!inside[u]){inside[u]=1;S.push(u);if(S.length>27)return {terminal:'conditional point implications exceed 27'};}
        }
      }
      for(let j=1;j<S.length;j++)for(let i=0;i<j;i++){
        const a=S[i],b=S[j],s=D[minus(a,b)];
        if(s<0)continue;
        const z=minus(s,add(a,b));if(!allowed[z])return {terminal:'forced point outside allowed domain'};
        if(!inside[z]){inside[z]=1;S.push(z);if(S.length>27)return {terminal:'forced hull exceeds 27'};}
      }
      const pairs=new Map();
      for(let j=1;j<S.length;j++)for(let i=0;i<j;i++){
        const a=S[i],b=S[j],d=minus(a,b),r=rep[d];
        if(!pairs.has(r))pairs.set(r,[]);pairs.get(r).push(d===r?a:b);
      }
      for(const [r,top]of pairs){
        if(top.length<3)continue;
        let canBePeriod=!mustNonshort.has(r)&&D[r]<=0&&!blocked(r,0);
        if(canBePeriod){
          const stabilized=new Set(S);for(const x of S){stabilized.add(add(x,r));stabilized.add(minus(x,r));}
          if(stabilized.size>27||[...stabilized].some(x=>!allowed[x]))canBePeriod=false;
        }
        const [x,y,z]=top,s=add(x,add(y,z)),d=minus(x,y);
        if(top.length>=4||!compatible(D,d,s,x,y,z)){
          if(!canBePeriod)return {terminal:'impossible repeated difference intersection'};
          periods.add(r);if(periods.size>1)return {terminal:'two independent periods of nonvector plane'};
          if(D[r]<0){D[r]=0;D[neg[r]]=0;changed=true;}
          for(let i=0;i<S.length;i++)for(const v of [r,neg[r]]){const q=add(S[i],v);if(!inside[q]){S.push(q);inside[q]=1;}}
        }else if(!canBePeriod&&[d,minus(z,x),minus(z,y)].some(u=>D[u]<0)){
          if(!impose(D,d,s,x,y,z))return {terminal:'incompatible compulsory intersection line'};
          changed=true;
        }
      }
      if(changed||initial!==S.length)continue;
      const missing=[...pairs].filter(([d])=>D[d]<0);
      if(!missing.length)return S.length===27?{positive:S.slice().sort((a,b)=>a-b),D}:{terminal:'proper closed subsystem'};
      missing.sort((a,b)=>b[1].length-a[1].length||a[0]-b[0]);
      let best=null;
      for(const [r,top]of missing){
        if(best&&best.length<=2)break;
        if(best&&top.length<2&&best.length<universe.length/4)break;
        const a=top[0],b=minus(a,r),existing=add(a,b),opts=[];
        const pool=S.length===27?S:universe;
        for(const z of pool){
          const s=add(existing,z);
          if(!compatible(D,r,s,a,b,z))continue;
          let ok=true,extra=0;const values=[];
          for(const q of top){
            const other=minus(q,r),y=minus(s,add(q,other));
            if(!allowed[y]||y===q||y===other||(!inside[y]&&++extra>27-S.length)){ok=false;break;}
            if(S.length===27&&!inside[y]){ok=false;break;}
            values.push(y);
          }
          if(ok)opts.push({r,s,a,b,z,values});
        }
        if(!opts.length)return {terminal:'no translated line sum for a realized direction'};
        if(!best||opts.length<best.length)best=opts;
      }
      return {branch:best,points:S,D};
    }
    throw Error('nonterminating closure iteration');
  }
  function descend(res,opt){
    const D=res.D.slice();if(!impose(D,opt.r,opt.s,opt.a,opt.b,opt.z))throw Error('stale branch');
    const points=[...new Set([...res.points,...opt.values])];
    return reduce(points,D);
  }
  function firstSum(s){
    const a=1376,b=9,r=1367,z=minus(s,add(a,b)),D=bare.slice();
    if(!allowed[z]||!impose(D,r,s,a,b,z))return {terminal:'prohibited compulsory 1367 assignment'};
    return reduce([...new Set([...root,z])],D);
  }
  return {firstSum,root:()=>reduce(root,bare.slice()),descend,reduce};
};
const [inputFile,closureFile,frontierFile,receiptDir,budgetArg,...maskPaths]=process.argv.slice(2);
const input=read(inputFile),closure=read(closureFile),frontier=read(frontierFile),budget=Number(budgetArg);assert.equal(frontier.uncompleted.length,28);
const extra=new Set([231,268,585,1315,1386]);const eligible=input.eligible_points.filter(x=>!extra.has(x));
const maskShapes=maskPaths.map(p=>{const m=read(p),b=inflateSync(Buffer.from(m.bitmask_zlib_base64,'base64'));assert.equal(hash(b),m.bitmask_sha256);return b});
assert.equal(maskShapes.length,5);const algebra=setup(input.required_points,eligible,input.catalogue);
const solver=makeSolver(algebra,input.required_points,eligible,input.certified_nonshort,maskShapes,closure);
mkdirSync(receiptDir,{recursive:true});
const context=hash(Buffer.concat([readFileSync(inputFile),readFileSync(closureFile),readFileSync(frontierFile),...maskPaths.map(p=>readFileSync(p))]));
for(const {sum} of frontier.uncompleted){
  const file=receiptDir+'/sum-'+String(sum).padStart(4,'0')+'.json';
  const work=existsSync(file)?read(file):{sum,context,visited:0,terminal_counts:{},pending:[[]],candidate:null};
  assert.equal(context,work.context);if(work.candidate||!work.pending.length)continue;
  const first=solver.firstSum(sum);let started=work.visited;
  const queue=work.pending.map(path=>({path,node:null,option:null}));
  while(queue.length&&work.visited-started<budget){
    const item=queue.pop(),path=item.path;let node=item.node;
    if(node!==null){node=solver.descend(node,item.option);}
    else {node=first;for(const signed of path){const opt=node.branch?.find(q=>q.s===signed);assert(opt);node=solver.descend(node,opt);}}
    work.visited++;
    if(node.terminal)work.terminal_counts[node.terminal]=(work.terminal_counts[node.terminal]||0)+1;
    else if(node.positive){work.candidate={points:node.positive,signed_table:[...node.D].flatMap((s,d)=>s<0?[]:[[d,s]]),path};break;}
    else for(let i=node.branch.length-1;i>=0;i--)queue.push({path:[...path,node.branch[i].s],node,option:node.branch[i]});
  }
  work.pending=queue.map(item=>item.path);
  work.status=work.candidate?'LOCAL 27-POINT CANDIDATE':work.pending.length?'UNRESOLVED':'EXCLUDED';
  work.ambient_completion_proved=false;writeFileSync(file+'.tmp',JSON.stringify(work)+'\n');renameSync(file+'.tmp',file);
  console.log(sum,work.status,work.visited,work.pending.length);
}
