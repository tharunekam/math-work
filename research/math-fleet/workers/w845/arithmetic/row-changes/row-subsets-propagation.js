"use strict";

function product(words,N,omit=new Set()){
  let p=Array(N+1).fill(0);p[0]=1;
  for(let k=1;k<=9;k++)if(!omit.has(k)){
    const next=p.slice(),s=words[k-1];
    for(let j=1;j<=s.length&&k*j<=N;j++){
      const sign=s[j-1]==="+"?1:-1;
      for(let n=k*j;n<=N;n++)next[n]+=sign*p[n-k*j];
    }
    p=next;
  }
  return p;
}

// The selected unrestricted rows from degree one, all other rows fixed through held.
// For N=held+1 all newly introduced signs in the frozen rows remain free.
function solve(seed,free,N,{limit=100000,look=15,held=N-1,order=0,joint=2,propagate=true,firstSigns=0,splitMask=0}={}) {
  if(!free.length||free.length>8||new Set(free).size!==free.length||N>held+1)throw Error("unsupported window");
  const rest=seed.map((s,j)=>s.slice(0,Math.floor(held/(j+1))));
  if(rest.some((s,j)=>s.length!==Math.floor(held/(j+1))))throw Error("short input");
  const K=Int32Array.from(product(rest,N,new Set(free))),full=2**free.length-1,co=Array.from({length:full+1},()=>K.slice()),C=co[full];
  const unsigned=product(Array.from({length:9},(_,i)=>'+'.repeat(Math.floor(N/(i+1)))),N);
  if(unsigned.some(v=>v>=2**30))throw Error('Integer bounds exceeded');
  let radiusCache=null, jointCache=null, linearCache=null;
  const fresh=Array.from({length:9},(_,i)=>i+1).filter(k=>!free.includes(k)&&N%k===0&&N>held);
  const prefix=free.map(()=>[]),counts=Array(N+1).fill(0),parity=Array(N+1).fill(0);parity[0]=1;
  for(let k=1;k<=9;k++)for(let n=k;n<=N;n++)parity[n]^=parity[n-k];
  let visits=0,capped=false,hit=null;
  function change(i,q,delta) {
    const bit=1<<i;
    for(let mask=bit;mask<=full;mask=(mask+1)|bit){
      const before=co[mask^bit],after=co[mask];
      for(let n=q;n<=N;n++)after[n]+=delta*before[n-q];
    }
  }
  function reachable(n){
    const last=Math.min(N,2*n+1,n+look);
    for(let t=n+1;t<=last;t++){
      let radius=radiusCache?.[n]?.[t-n];
      if(radius===undefined){radius=t===N?fresh.length:0;
        for(let i=0;i<free.length;i++){const k=free[i];for(let q=k*(Math.floor(n/k)+1);q<=t;q+=k)radius+=Math.abs(co[full^(1<<i)][t-q]);}
        if(radiusCache){if(!radiusCache[n])radiusCache[n]=[];radiusCache[n][t-n]=radius;}
      }
      if(Math.abs(C[t])>radius+parity[t])return false;
    }
    return true;
  }
  function coupled(n){
    if(!joint||n<8)return true;
    const last=Math.min(N,n+look,2*n+1);
    let cuts=jointCache?.[n];
    if(!cuts){
      cuts=[];
      // Each column below is one future row bit. Products involving two
      // future bits start above last, so these are exact integer projections.
      const cols=[];
      for(let i=0;i<free.length;i++){
        const k=free[i],v=co[full^(1<<i)];
        for(let q=k*(Math.floor(n/k)+1);q<=last;q+=k)cols.push([q,v]);
      }
      for(let b=n+2;b<=last;b++)for(let a=Math.max(n+1,b-joint);a<b;a++)for(let sign of [-1,1]){
        let r=parity[a]+parity[b]+(b===N?fresh.length:0);
        for(const [q,v] of cols) if(q<=b)r+=Math.abs((q<=a?v[a-q]:0)+sign*v[b-q]);
        cuts.push(a,sign*b,r);
      }
      if(jointCache)jointCache[n]=cuts;
    }
    for(let i=0;i<cuts.length;i+=3){
      const b=cuts[i+1];
      if(Math.abs(C[cuts[i]]+(b>0?C[b]:-C[-b]))>cuts[i+2])return false;
    }
    return true;
  }
  function consistent(n){
    if(!propagate||n<7)return true;
    const stop=Math.min(N,n+look,2*n+1),length=stop-n;if(!length)return true;
    let sys=linearCache?.[n];
    if(!sys){
      const cols=[],equations=Array.from({length},()=>[]),radius=new Int32Array(length);
      for(let d=0;d<length;d++)radius[d]=parity[n+1+d]+(n+1+d===N?fresh.length:0);
      for(let i=0;i<free.length;i++){
        const k=free[i],w=co[full^(1<<i)];for(let q=k*(Math.floor(n/k)+1);q<=stop;q+=k){
          const idx=cols.length,terms=[];for(let t=q;t<=stop;t++){const a=w[t-q];if(!a)continue;
            const d=t-n-1;terms.push([d,a]);equations[d].push([idx,a]);radius[d]+=Math.abs(a);}
          cols.push(terms);
        }
      }
      sys={cols,equations,radius};
      if(linearCache)linearCache[n]=sys;
    }
    const {cols,equations,radius}=sys,r=radius.slice(),b=C.slice(n+1,stop+1),fixed=new Int8Array(cols.length);
    let changed;
    do{changed=false;
      for(let d=0;d<length;d++){
        const slack=r[d]-Math.abs(b[d]);if(slack<0)return false;if(!b[d])continue;
        const sign=b[d]>0?-1:1;
        for(let [j,a] of equations[d]){
          if(fixed[j]||2*Math.abs(a)<=slack)continue;
          const v=sign*(a>0?1:-1);fixed[j]=v;changed=true;
          for(const [e,ae] of cols[j]){r[e]-=Math.abs(ae);b[e]+=v*ae;}
        }
      }
    }while(changed);return true;
  }
  function dfs(n){
    if(++visits>limit){capped=true;return;}
    if(n===look+1){radiusCache=[];jointCache=[];linearCache=[];}
    const here=[];for(let i=0;i<free.length;i++)if(n%free[i]===0)here.push(i);
    for(let mask=0;mask<2**here.length;mask++){
      let allowed=true;for(let j=0;j<here.length;j++){const i=here[j],k=free[i];if(n===k&&(splitMask>>i&1)){const st=seed[k-1][0],fav=order===0?1:st==='-'?-1:1;const x=(mask>>j&1)?-fav:fav;if((x<0)!==Boolean(firstSigns>>i&1))allowed=false;}}if(!allowed)continue;
      for(let j=0;j<here.length;j++){
        const i=here[j],k=free[i],a=seed[k-1][n/k-1];let pref=order===0?1:a==='-'?-1:1;if(order>=2&&((n*65537+k*32771+order*24593)%19===0))pref=-pref;const t=(mask>>j)&1?-pref:pref;change(i,n,t);prefix[i].push(t);
      }
      if(Math.abs(C[n])<=parity[n]+(n===N?fresh.length:0)){
        counts[n]++;
        if(n===N){
          const trial=rest.slice();
          free.forEach((k,i)=>{trial[k-1]=prefix[i].map(t=>t===1?"+":"-").join("");});
          for(let tail=0;tail<2**fresh.length;tail++){
            let sum=C[n];fresh.forEach((k,j)=>{const t=tail>>j&1?-1:1;sum+=t;trial[k-1]=rest[k-1]+(t===1?"+":"-");});
            if(Math.abs(sum)>1)continue;
            const out=product(trial,N);
            if(out.some(x=>Math.abs(x)>1))throw Error("independent replay disagrees");
            hit={rows:trial,coefficients:out};break;
          }
          if(!hit)throw Error("parity completion failed");
        }else if(reachable(n)&&coupled(n)&&consistent(n))dfs(n+1);
      }
      for(let j=here.length-1;j>=0;j--){const i=here[j],t=prefix[i].pop();change(i,n,-t);}
      if(hit||capped)break;
    }
    if(n===look+1){radiusCache=null;jointCache=null;linearCache=null;}
  }
  dfs(1);return {free,N,held,visits,capped,complete:!capped&&!hit,maxSeen:counts.findLastIndex(x=>x>0),hit};
}
module.exports={solve,product};