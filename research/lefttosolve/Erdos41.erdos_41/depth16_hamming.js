function neighborhood(start,p,q,holes,stop=true) {
  const n=start.length, cap=Array.from({length:n},(_,i)=>Math.floor((p*(i+1)**3-1)/q));
  const row=start.map((x,i)=>holes.includes(i)?-1:x);
  if(row.some((x,i)=>x>cap[i]))return {tested:0,nodes:0,solutions:0,witness:null};
  const fixed=row.filter(x=>x>=0),lim=3*cap[n-1]+4,mask=new Uint8Array(lim);
  const pairs=[];
  for(let i=0;i<fixed.length;i++)for(let j=i;j<fixed.length;j++){
    pairs.push(fixed[i]+fixed[j]);
    for(let k=j;k<fixed.length;k++){const s=fixed[i]+fixed[j]+fixed[k];if(mask[s])throw Error('non-B3 seed');mask[s]=1;}
  }
  let tested=0,nodes=0,solutions=0,witness=null;
  function dfs(k) {
    nodes++;
    if(k===holes.length){solutions++;if(!witness)witness=row.slice();return stop;}
    const i=holes[k];
    let lo=i,hi=cap[i];
    for(let a=i-1;a>=0;a--)if(row[a]>=0){lo=Math.max(lo,row[a]+i-a);break;}
    for(let a=i+1;a<n;a++)if(row[a]>=0){hi=Math.min(hi,row[a]-(a-i));break;}
    for(let x=lo;x<=hi;x++) {
      if(x===start[i])continue;
      tested++;
      if(mask[3*x]||fixed.some(a=>mask[2*x+a])||pairs.some(s=>mask[x+s]))continue;
      const old=pairedAdd(x);row[i]=x;if(dfs(k+1))return true;
      row[i]=-1;fixed.pop();pairs.length=old;
      for(const a of fixed)mask[2*x+a]=0;
      for(const s of pairs)mask[x+s]=0;
      mask[3*x]=0;
    }
    return false;
  }
  function pairedAdd(x){
    for(const s of pairs)mask[x+s]=1;
    for(const a of fixed)mask[2*x+a]=1;
    mask[3*x]=1;
    const old=pairs.length;for(const a of fixed)pairs.push(x+a);pairs.push(2*x);fixed.push(x);return old;
  }
  dfs(0);return {tested,nodes,solutions,witness};
}

function* subsets(xs, n, prefix = []) {
  if (!n) { yield prefix; return; }
  for (let j=0;j<=xs.length-n;j++) yield* subsets(xs.slice(j+1),n-1,[...prefix,xs[j]]);
}

const centers = {
  "incumbent": {
    "row": [
      0,
      3,
      18,
      26,
      43,
      107,
      160,
      263,
      386,
      602,
      874,
      1185,
      1495,
      1854,
      2292,
      2714
    ],
    "forced": 11
  },
  "optimum15": {
    "row": [
      0,
      4,
      5,
      23,
      44,
      55,
      169,
      267,
      462,
      614,
      824,
      1056,
      1347,
      1719,
      2074,
      10000
    ],
    "forced": 15
  }
};
if (typeof require !== "undefined" && require.main === module) {
  const [which, maximum="8"] = process.argv.slice(2);
  if (which==="fixtures") {
    const direct = function(c){let nodes=0,solutions=0,witness=null;const r=[];function dfs(k){if(k===c.start.length){nodes++;const s=new Set();for(let i=0;i<k;i++)for(let j=i;j<k;j++)for(let l=j;l<k;l++){const t=r[i]+r[j]+r[l];if(s.has(t))return;s.add(t)}solutions++;if(!witness)witness=r.slice();return}const cap=Math.floor((c.p*(k+1)**3-1)/c.q);let lo=k?r[k-1]+1:0,hi=cap;if(!c.holes.includes(k)){lo=Math.max(lo,c.start[k]);hi=Math.min(hi,c.start[k]);}for(let x=lo;x<=hi;x++){if(c.holes.includes(k)&&x===c.start[k])continue;r[k]=x;dfs(k+1)}}dfs(0);return {nodes,solutions,witness}};
    for (const c of [{"start":[0,1,4,13],"p":2,"q":3,"holes":[1,2]},{"start":[0,1,4,13,40],"p":1,"q":2,"holes":[2,3]},{"start":[0,1,4,13,40],"p":2,"q":5,"holes":[3,4]},{"start":[0,2,7,24,44],"p":1,"q":2,"holes":[1,3,4]},{"start":[0,1,4,13,40,121],"p":3,"q":5,"holes":[2,4]}]) {
      const r=neighborhood(c.start,c.p,c.q,c.holes,false), ref=direct(c);
      if (r.solutions!==ref.solutions || JSON.stringify(r.witness)!==JSON.stringify(ref.witness)) throw Error("fixture mismatch");
      console.log(JSON.stringify({case:c,typed:r,brute:ref}));
    }
  } else {
    const {row,forced}=centers[which];
    const candidates=Array.from({length:15},(_,i)=>i+1).filter(i=>i!==forced);
    for (let m=1;m<=Number(maximum);m++) {
      let nodes=0,tested=0,branches=0,witness=null;const start=Date.now();
      for (const extra of subsets(candidates,m-1)) {
        const holes=[...extra,forced].sort((a,b)=>a-b), r=neighborhood(row,395,576,holes);
        nodes+=r.nodes;tested+=r.tested;branches++;
        if (r.witness) {witness={holes,row:r.witness};break;}
      }
      console.log(JSON.stringify({m,nodes,tested,branches,ms:Date.now()-start,witness}));
      if (witness) break;
    }
  }
}
