function genericColours(n,word,duplicates,omissions,emit,limit=1000000) {
  const pairs=[],id=Array.from({length:n},()=>Array(n).fill(-1)),ordinary=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){id[i][j]=id[j][i]=pairs.length;pairs.push([i,j]);}
  let bit=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++,bit++)
    if(word[bit]==="1")ordinary.push([i,j,k]);
  const marks=new Int8Array(pairs.length);for(const[a,b]of duplicates)marks[id[a][b]]=2;for(const[a,b]of omissions)marks[id[a][b]]=-2;
  const raw=[],opp=pairs.map(()=>[]);
  for(const [a,b,c]of ordinary){
    const face=[id[a][b],id[a][c],id[b][c]];
    if(face.some(v=>marks[v]===-2))continue;
    const free=face.filter(v=>marks[v]===0);
    if(free.length<2)throw Error("two marked spokes on occupied triple");
    if(free.length===2){const[x,y]=free;opp[x].push(y);opp[y].push(x);}
    else raw.push(free);
  }
  const named=new Int16Array(pairs.length);let vars=0;
  for(let i=0;i<pairs.length;i++)if(marks[i]===0&&!named[i]){
    named[i]=++vars;
    const q=[i];for(let j=0;j<q.length;j++)for(const x of opp[q[j]]){
      if(named[x]===named[q[j]])return {count:"0",nodes:0,variables:vars};
      if(!named[x]){named[x]=-named[q[j]];q.push(x);}
    }
  }
  const clauses=[];
  for(const p of raw){
    const c=Array.from(new Set(p.map(i=>named[i])));
    if(c.some(x=>c.includes(-x)))continue;
    clauses.push(c,c.map(v=>-v));
  }
  let nodes=0;
  function sum(v){
    if(++nodes>limit)throw Error("partial");
    for(;;){
      let chosen=null,changed=false;
      for(const clause of clauses){
        const open=[];let trueLit=false;
        for(const lit of clause){const val=v[Math.abs(lit)];
          if(!val)open.push(lit);else if(val===(lit>0?1:-1)){trueLit=true;break;}}
        if(trueLit)continue;
        if(open.length===0)return 0n;
        if(open.length===1){const t=open[0];v[Math.abs(t)]=t>0?1:-1;changed=true;}
        else if(!chosen||open.length<chosen.length)chosen=open;
      }
      if(changed)continue;
      if(!chosen){
        const free=[];
        for(let i=1;i<=vars;i++)if(!v[i])free.push(i);
        function finish(j){
          if(j<free.length){const s=free[j];v[s]=1;finish(j+1);v[s]=-1;finish(j+1);v[s]=0;return;}
          let out="";
          for(let p=0;p<marks.length;p++){
            if(marks[p]===2)out+="D";
            else if(marks[p]===-2)out+="X";
            else {const u=named[p];out+=v[Math.abs(u)]*(u>0?1:-1)>0?"1":"0";}
          }
          emit(out);
        }
        finish(0);
        return 1n<<BigInt(free.length);
      }
      const p=Math.abs(chosen[0]),left=v.slice(),right=v.slice();
      left[p]=1;right[p]=-1;
      return sum(left)+sum(right);
    }
  }
  try{const count=sum(new Int8Array(vars+1));return {count:String(count),nodes,variables:vars};}
  catch(e){if(e.message!=="partial")throw e;return {count:null,nodes,variables:vars};}
}

const pop=new Uint8Array(16384);for(let i=1;i<pop.length;i++)pop[i]=1+pop[i&(i-1)];
function extensionCounter(){
 const flags=c=>c==='D'?3:c==='1'?1:c==='0'?2:0;
 const ix=Array.from({length:13},()=>new Uint8Array(13));let j=0;
 for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)ix[a][b]=ix[b][a]=j++;
 const cache=new Map,rc=new Uint8Array(4096),bc=new Uint8Array(4096);
 return function test(z,c,r,link){
  const [mu,mv,d,f,C,h,tu,tv,au,av]=r,need=mu-d,bu=64+tu-(218-mv)-C,eps=mu+au-179+tv;
  const W=Array.from({length:13},(_,j)=>j).filter(j=>j!==z),u0=new Uint8Array(13),missD=new Uint8Array(13);
  for(const i of W){u0[i]=flags(c[ix[z][i]]);for(const j of W)if(i<j&&c[ix[i][j]]==='X'){missD[i]++;missD[j]++;}}
  W.sort((a,b)=>u0[a]-u0[b]||missD[b]-missD[a]||a-b);
  let oldR=0,oldB=0;const blank=[],red=new Uint16Array(12),blue=new Uint16Array(12);
  for(let i=0;i<12;i++){if(u0[W[i]]&1)oldR|=1<<i;if(u0[W[i]]&2)oldB|=1<<i;
   for(let j=i+1;j<12;j++){const t=c[ix[W[i]][W[j]]];if(t==='X')blank.push(1<<i|1<<j);else{const a=t==='1'?red:blue;a[i]|=1<<j;a[j]|=1<<i;}}
  }
  if(h!==blank.length)throw Error('blank budget');
  const key=[f,C,au,h,eps,bu,oldR,oldB,...blank].join(',');
  let masks=cache.get(key);if(!masks){const ar=[];
   for(let nz=0;nz<=eps;nz++){const ds=bu-12+nz;for(let D=0;D<4096;D++)if(pop[D]===ds){
     const es=blank.filter(e=>(e&D)===e),k=ds-au;if(es.length<k)continue;
     if(k>0){let cover=es.length;for(let S=D;;S=(S-1)&D){if(pop[S]<cover&&es.every(e=>e&S))cover=pop[S];if(!S)break;}if(cover<k)continue;}
     const free=4095^D;for(const Z of nz?Array.from({length:12},(_,i)=>1<<i).filter(i=>i&free):[0]){
      const rest=free^Z;for(let R=rest;;R=(R-1)&rest){const a=D|R,b=D|(rest^R),allowed=4095^((C>0?(a&oldR):0)|(C===2?(b&oldB):0));
       if(pop[allowed]>=f)ar.push(a|(b<<12));if(!R)break;}}
   }}masks=Int32Array.from(ar);cache.set(key,masks);
  }
  if(!masks.length)return [0,0,0];for(let m=1;m<4096;m++){const p=m&-m,i=31-Math.clz32(p),s=m^p;rc[m]=rc[s]+pop[red[i]&s];bc[m]=bc[s]+pop[blue[i]&s];}
  let prior=0,tally=0;
  for(const pair of masks){const a=pair&4095,b=pair>>>12,total=66-rc[a]-bc[b];if(total<need)continue;prior++;
   const allow=4095^((C>0?(a&oldR):0)|(C===2?(b&oldB):0)),L=new Uint16Array(12);
   for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)if(link[z][W[i]]>>W[j]&1){
    const P=1<<i|1<<j;if((a&P)===P&&(red[i]>>j&1)||(b&P)===P&&(blue[i]>>j&1))continue;L[i]|=1<<j;L[j]|=1<<i;}
   for(let X=allow;;X=(X-1)&allow){if(pop[X]===f){tally++;let blocked=0;
     for(let s=X;s;s&=s-1)blocked+=pop[L[31-Math.clz32(s&-s)]&(s&(s-1))];
     if(total-blocked>=need)throw Error('remaining candidate '+[mu,mv,d,f,C,h,z,a,b,X]);}
    if(!X)break;}
  }
  return [masks.length,prior,tally];
 };}

function run172Word(word,z,D,checker){
 const tri=[],g=Array.from({length:13},()=>new Uint16Array(13)),deg=new Uint8Array(13);let j=0;
 for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)for(let c=b+1;c<13;c++,j++)if(word[j]==='1'){deg[a]++;deg[b]++;deg[c]++;g[a][b]|=1<<c;g[b][a]|=1<<c;g[a][c]|=1<<b;g[c][a]|=1<<b;g[b][c]|=1<<a;g[c][b]|=1<<a;}
 const d=172-deg[z],q=d-126;if(d!==131&&d!==132)return [d,0,0,0,0];const row=[172,172,d,q,1,0,1,1,6,6],du=[];
 for(let i=0;i<13;i++)if(D>>i&1){if(g[z][i]&D)throw Error('bad six-set');du.push([z,i]);}
 let s=0,n=0,p=0,x=0;const ans=genericColours(13,word,du,[],c=>{s++;const a=checker(z,c,row,g);n+=a[0];p+=a[1];x+=a[2];});if(ans.count===null||Number(ans.count)!==s)throw Error('incomplete old colouring');
 return [d,s,n,p,x];
}
module.exports={run172Word,extensionCounter};
