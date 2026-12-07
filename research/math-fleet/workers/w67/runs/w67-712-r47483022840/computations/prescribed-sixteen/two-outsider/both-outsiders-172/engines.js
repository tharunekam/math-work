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
function doubleTight(r){return r[0]+r[8]===179-r[7]&&r[1]+r[9]===179-r[6];}
function nineTypes(r){
 const [mu,mv,d,f,C,h,tu,tv,au,av]=r,du=au+h,dv=av+h,CM=[0,1,3][C],types=[];
 for(const u of [1,2,3])for(const v of [1,2,3])types.push([u,v]);const c=Array(9).fill(0),x=Array(9).fill(0);
 let trials=0,pass=0;
 function subsets(i,left){if(i<9){const hi=(CM&types[i][0]&types[i][1])?0:Math.min(left,c[i]);for(let a=0;a<=hi;a++){x[i]=a;subsets(i+1,left-a);}return;}
  if(left||c[8]-x[8]<h)return;trials++;let U=h,V=h,uv=2*h;
  for(let j=0;j<9;j++)for(let k=j;k<9;k++){
   const p=j===k?c[j]*(c[j]-1)/2:c[j]*c[k],q=j===k?x[j]*(x[j]-1)/2:x[j]*x[k],
     a=types[j][0]&types[k][0],b=types[j][1]&types[k][1];
   const m=Math.max(2-Number(!!(a&1))-Number(!!(b&1)),2-Number(!!(a&2))-Number(!!(b&2)));
   uv+=p*m-q*Math.max(0,m-1);if(a!==3)U+=p;if(b!==3)V+=p;
  }
  if(U>=mu-d&&V>=mv-d&&uv>=mu+mv-2*d)pass++;
 }
 function parts(i,left,a,b){if(a<0||b<0||a>left||b>left)return;
 if(i===9){if(!left&&!a&&!b&&c[8]>=2*h)subsets(0,f);return;}
 for(let n=0;n<=left;n++){c[i]=n;parts(i+1,left-n,a-(types[i][0]===3?n:0),b-(types[i][1]===3?n:0));}}
 parts(0,12,du,dv);return {trials,pass};
}
function priorFlags(words,rows,visit){
 const pairs=[],tri=[];for(let i=0;i<13;i++)for(let j=i+1;j<13;j++){pairs.push([i,j]);for(let k=j+1;k<13;k++)tri.push([i,j,k]);}
 const spec=new Map();for(const [i,r]of rows.entries()){
  const [mu,mv,d,f,C,h,tu,tv,au,av]=r,ex=mv+av-179+tu,budget=64+tv-(218-mu)-C;
  const key=[d,av,h,ex,budget].join(',');if(!spec.has(key))spec.set(key,{d,av,h,ex,budget,rows:[]});spec.get(key).rows.push(i);
 }
 const pool={};for(const s of spec.values())(pool[s.d]??=[]).push(s);
 const count={inputs:0,centres:0,flags:0,marks:0,colours:0};
 for(const [ii,word]of words.entries()){
  count.inputs++;const deg=new Uint8Array(13),g=Array.from({length:13},()=>new Uint16Array(13));let e=0;
  for(const [j,[a,b,c]]of tri.entries())if(word[j]==='1'){e++;deg[a]++;deg[b]++;deg[c]++;
   g[a][b]|=1<<c;g[b][a]|=1<<c;g[a][c]|=1<<b;g[c][a]|=1<<b;g[b][c]|=1<<a;g[c][b]|=1<<a;}
  for(let z=0;z<13;z++){const sp=pool[e-deg[z]];if(!sp)continue;const W=8191^(1<<z);let alpha=0;
   function ind(m,n){alpha=Math.max(alpha,n);for(let s=m;s;s&=s-1){if(n+pop[s]<=alpha)break;const p=s&-s,v=31-Math.clz32(p);ind((s^p)&~g[z][v],n+1);}}
   ind(W,0);if(!sp.some(t=>t.av===alpha))continue;count.centres++;
   for(const t of sp)if(t.av===alpha)for(let nz=0;nz<=t.ex;nz++){
    const size=t.budget-12+nz;
    function gen(D,left,n,h){if(n===size){
     if(h<t.h-t.ex+nz)return;count.flags++;const dup=[],required=[];
     for(let s=D;s;s&=s-1){const i=31-Math.clz32(s&-s);dup.push([z,i]);for(let tt=(s&(s-1))&g[z][i];tt;tt&=tt-1)required.push([i,31-Math.clz32(tt&-tt)]);}
     const extra=t.h-h;if(extra>1||nz>1)throw Error('unsupplied slack');
     const op=extra?pairs.filter(([i,j])=>i!==z&&j!==z&&!required.some(([a,b])=>a===i&&b===j)):[null];
     const ns=nz?Array.from({length:13},(_,i)=>i).filter(i=>i!==z&&!(D>>i&1)):[null];
     for(const p of op)for(const b of ns){const misses=required.slice();if(p)misses.push(p);if(b!==null)misses.push([z,b]);count.marks++;
      let nn=0;const v=genericColours(13,word,dup,misses,c=>{nn++;visit(ii,z,t.rows,c,word,g);});if(v.count===null||Number(v.count)!==nn)throw Error('incomplete colour enumeration');
      count.colours+=nn;
     }return;
    }for(let s=left;s;s&=s-1){if(n+pop[s]<size)break;const p=s&-s,i=31-Math.clz32(p),hh=h+pop[D&g[z][i]];if(hh<=t.h)gen(D|p,s^p,n+1,hh);}}
    gen(0,W,0,0);
   }
  }
 }return count;
}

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
function profileList(subflags){
 const rows=subflags(218).list.filter(t=>t[6]>=1&&t[7]>=1);
 const reduced=rows.filter(t=>{const [mu,mv,d,f,C,h,tu,tv]=t;
  for(const[m,n,e] of [[mu,mv,tu],[mv,mu,tv]]){const s=64+e-(218-n)-C-12;
   if(m-h>(s>=8?168:s===7?171:s===6?173:174)||s>=7&&m-h===171&&m-d-h>36)return false;
  }return true;});
 const ok=reduced.filter(t=>!doubleTight(t)||nineTypes(t).pass>0);
 return {total:rows.length,reduced:reduced.length,tight:reduced.filter(doubleTight).length,accepted:ok};
}

module.exports={priorFlags,doubleTight,nineTypes,extensionCounter,profileList};
