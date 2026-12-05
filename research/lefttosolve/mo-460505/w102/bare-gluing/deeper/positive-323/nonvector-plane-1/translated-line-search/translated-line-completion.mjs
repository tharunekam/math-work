import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';

const setup = (P,U,record)=>{const n=2187,A=new Int16Array(n*n),neg=new Int16Array(n),sub=new Int16Array(n*n),rep=new Int16Array(n);for(let x=0;x<n;x++)for(let y=0;y<n;y++)A[x*n+y]=3*A[Math.floor(x/3)*n+Math.floor(y/3)]+(x+y)%3;for(let x=0;x<n;x++){neg[x]=A[x*n+x];rep[x]=Math.min(x,neg[x])}for(let x=0;x<n;x++)for(let y=0;y<n;y++)sub[x*n+y]=A[x*n+neg[y]];const D=new Int16Array(n).fill(-1);D[1]=D[2]=0;const enc=v=>v.reduce((k,a)=>3*k+a,0);
for(const [i,j,k] of record.specification){const xs=[[i,0],[j,0],[k,1]].map(([v,sh])=>enc(record.rows[v].concat((record.phases[v]+sh)%3)));const t=A[xs[0]*n+A[xs[1]*n+xs[2]]];for(const x of xs)for(const y of xs)if(x!==y){const d=sub[x*n+y];if(D[d]>=0&&D[d]!==t)throw Error('bad');D[d]=t}}
return {n,A,neg,sub,rep,D}};
const buildSolver = (algebra, root, available, notShort, forbidden, otherRequired={})=>{
  const {n,A,neg,sub,rep,D:bare}=algebra;
  const add=(a,b)=>A[a*n+b],minus=(a,b)=>sub[a*n+b], allowed=new Uint8Array(n);
  [...root,...available].forEach(x=>allowed[x]=1);
  const universe=[...root,...available].sort((a,b)=>a-b);
  const mustNonshort=new Set(notShort);
  for(let d=1;d<n;d++)if(bare[d]>0){mustNonshort.add(rep[d]);mustNonshort.add(rep[bare[d]])}
  const blocked=(d,s)=>forbidden.some(bits=>{const k=rep[d]*n+s;return bits[k>>3]&(1<<(k%8));});
  function compatible(D,d,s,x,y,z){
    if(z===x||z===y)return false;
    const ds=[d,minus(z,x),minus(z,y)];
    for(const u of ds){
      if((D[u]>=0&&D[u]!==s)||blocked(u,s)||(!s&&mustNonshort.has(rep[u])))return false;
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
  return {root:()=>reduce(root,bare.slice()),descend,reduce};
};
const search = (sol,initial,budget)=>{let seen=0,branch=0,forced=0,positive=null;const hist={},stack=[initial];let peak=0;while(stack.length&&seen<budget){const state=stack.pop();seen++;if(state.terminal){hist[state.terminal]=(hist[state.terminal]||0)+1;continue}if(state.positive){positive=state.positive;break}peak=Math.max(peak,state.points.length);branch++;if(state.branch.length===1)forced++;for(let i=state.branch.length-1;i>=0;i--)stack.push(sol.descend(state,state.branch[i]));}return {seen,branch,forced,hist,fully_exhausted:!stack.length&&!positive,pending:stack.length,positive,peak}};

const [inputPath, first, last, budgetArg, output] = process.argv.slice(2);
const input = JSON.parse(readFileSync(inputPath));
assert.equal(input.required_points.length,18); assert.equal(input.eligible_points.length,597);
assert.equal(new Set(input.certified_nonshort).size,133);
const algebra = setup(input.required_points,input.eligible_points,input.catalogue);
const solver = buildSolver(algebra,input.required_points,input.eligible_points,input.certified_nonshort,[]);
const root = solver.root();
assert.equal(root.branch.length,180); assert(root.branch.every(v=>v.r===1367));
const results=[];
for (const [index,choice] of root.branch.entries()) {
  if(index<Number(first)||index>=Number(last)) continue;
  results.push({index, sum:choice.s, required:choice.values, ...search(solver,solver.descend(root,choice),Number(budgetArg))});
}
writeFileSync(output,JSON.stringify({sample:323,plane:1,conditional_point:238,direction:1367,index_range:[Number(first),Number(last)],node_budget:Number(budgetArg),results,ambient_completion_proved:false})+'\n');
