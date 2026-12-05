'use strict';
function links11(bits,target,cap,leaf){
const n=11,mask=2047,pc=new Uint8Array(2048),id=x=>31-Math.clz32(x&-x),finite=[0,0,0,1,3,7,14,23,36,54,75,102,136];for(let i=1;i<2048;i++)pc[i]=pc[i&(i-1)]+1;let face=Array.from({length:n},()=>new Uint16Array(n)),deg=new Int8Array(n),es=[],pairs=[];let at=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){pairs.push([i,j]);for(let k=j+1;k<n;k++,at++)if(bits[at]==='1'){es.push((1<<i)|(1<<j)|(1<<k));deg[i]++;deg[j]++;deg[k]++;for(let [a,b,c]of [[i,j,k],[i,k,j],[j,k,i]]){face[a][b]|=1<<c;face[b][a]|=1<<c;}}}
let p=es.length,wanted=target-p,req=new Uint16Array(n),lower=Array.from(deg,d=>Math.max(0,wanted-d));
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){if((face[i][j]>>k)&1)continue;if(face[i][j]&face[i][k]&face[j][k])continue;req[i]|=(1<<j)|(1<<k);req[j]|=(1<<i)|(1<<k);req[k]|=(1<<i)|(1<<j);}
for(let [i,j] of pairs)if((req[i]>>j&1)&&(req[i]&req[j]&face[i][j]))return {qualifies:false,nodes:0,links:[],stopped:false};
const subs=new Uint8Array(2048);for(let U=1;U<2048;U++){let k=id(U),W=U&(U-1),d=0;for(let y=W;y;y&=y-1)d+=pc[face[k][id(y)]&W];subs[U]=subs[W]+d/2;}
let C=Array.from({length:n+1},()=>Array(n+1).fill(0));for(let i=0;i<=n;i++){C[i][0]=C[i][i]=1;for(let j=1;j<i;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];}
const pl=pairs.map(([i,j])=>target-75-deg[i]-deg[j]+pc[face[i][j]]);let nodes=0,stopped=false,links=[];function dfs(U,linksOf,allowed,used){if(stopped)return;if(++nodes>cap){stopped=true;return;}let left=wanted-used,r=pc[U];if(left+subs[U]>finite[r+1]&&r+1<finite.length)return;if(!U){if(left===0)leaf(linksOf);return;}let lows=lower.slice(),hi=new Int8Array(n),d=new Int8Array(n),av=new Uint16Array(n);for(let i=0;i<n;i++){d[i]=pc[linksOf[i]];av[i]=U&(1<<i)?U&allowed[i]:0;hi[i]=d[i]+pc[av[i]];if(req[i]&U&~allowed[i]&&(U&(1<<i)))return;}for(let j=0;j<pairs.length;j++){let[a,b]=pairs[j],L=pl[j],sel=(linksOf[a]>>b)&1;if((U&(1<<a))&&(U&(1<<b))){let v=left+subs[U^(1<<a)^(1<<b)]-finite[r-1]+d[a]+d[b];L=Math.max(L,v);}if(hi[a]+hi[b]-sel<L)return;lows[a]=Math.max(lows[a],L+sel-hi[b]);lows[b]=Math.max(lows[b],L+sel-hi[a]);}
let suma=0,suml=0;for(let bs=U;bs;bs&=bs-1){let i=id(bs),local=left+subs[U^(1<<i)]-finite[r];lows[i]=Math.max(lows[i],local+d[i],d[i]+pc[req[i]&U]);let l=Math.max(0,lows[i]-d[i]),a=pc[av[i]];if(l>a)return;suml+=l;suma+=a;}if(2*left<suml||2*left>suma)return;
let budget=suma/2-left;if(budget<r*(r-1)/6){let a=av.slice();for(let ss=U;ss;ss&=ss-1){let i=id(ss);for(let js=a[i]&~((2<<i)-1);js;js&=js-1){let j=id(js);if(!(a[i]&(1<<j)))continue;let ks=a[i]&a[j]&face[i][j]&~((2<<j)-1);if(!ks)continue;if(--budget<0)return;let k=id(ks);a[i]&=~((1<<j)|(1<<k));a[j]&=~((1<<i)|(1<<k));a[k]&=~((1<<i)|(1<<j));}}}
let best=-1,bl=0,bh=0,width=1e12;
for(let bs=U;bs;bs&=bs-1){let i=id(bs),a=pc[av[i]],must=pc[req[i]&U],l=Math.max(0,lows[i]-d[i]),mn=Math.max(l,left-(suma/2-a)),mx=Math.min(a,left,2*left-suml+l);if(mn>mx)return;let ways=0;for(let s=mn;s<=mx;s++)ways+=C[a-must][s-must]??0;if(ways<width){width=ways;best=i;bl=mn;bh=mx;}}let W=U^(1<<best),ms=req[best]&W,fr=av[best]&~ms,sub=fr;for(;;){let sel=sub|ms,k=pc[sel];if(k>=bl&&k<=bh){const y=linksOf.slice(),a=allowed.slice();y[best]|=sel;for(let bs=sel;bs;bs&=bs-1){let j=id(bs);y[j]|=1<<best;a[j]&=~(face[best][j]&sel);}dfs(W,y,a,used+k);if(stopped)return;}if(!sub)break;sub=(sub-1)&fr;}
}dfs(mask,new Uint16Array(n),Uint16Array.from({length:n},(_,i)=>mask^(1<<i)),0);return{qualifies:true,nodes,links,stopped};}

function buildPacking() {
  const pairs=[], triples=[], tp=[], pidx=Array.from({length:12},()=>[]);
  for(let i=0;i<12;i++)for(let j=i+1;j<12;j++){
    pidx[i][j]=pairs.length;pairs.push((1<<i)|(1<<j));
    for(let k=j+1;k<12;k++)triples.push((1<<i)|(1<<j)|(1<<k));
  }
  for(const t of triples)tp.push(pairs.map((p,j)=>(p&t)===p?j:-1).filter(j=>j>=0));
  const shapes={},subsets={3:[],4:[],5:[]},allOpts=new Map();
  function list(n,Z,start){
    if(Z.length<n){for(let i=start;i<=12-n+Z.length;i++)list(n,Z.concat(i),i+1);return;}
    const mask=Z.reduce((m,v)=>m|(1<<v),0),ps=pairs.map((p,i)=>(p&mask)===p?i:-1).filter(i=>i>=0);
    const ts=triples.map((t,j)=>(t&mask)===t?j:-1).filter(j=>j>=0);
    const tri=ts.map(k=>ps.reduce((a,p,l)=>tp[k].includes(p)?a|(1<<l):a,0));
    const s={mask,ps,ts,tri,n};shapes[mask]=s;subsets[n].push(s);
  }
  for(const n of [3,4,5])list(n,[],0);
  function minimumCover(s,pattern){
    const key=s.n*1024+pattern;
    if(!pattern)return 0;if(allOpts.has(key))return allOpts.get(key);let k=31-Math.clz32(pattern&-pattern);
    let best=99;for(let j=0;j<s.ps.length;j++)if((s.tri[k]>>j)&1){let left=pattern;for(let i=0;i<s.ts.length;i++)if((s.tri[i]>>j)&1)left&=~(1<<i);
      best=Math.min(best,1+minimumCover(s,left));}allOpts.set(key,best);return best;
  }
  function packed(bits,cd,D) {
    const floor=Array.from(cd,x=>Math.max(0,4-x)),start=floor.reduce((a,b)=>a+b,0);
    if(start>D)return [];const needs=[];
    for(const n of [3,4,5]){
      for(const s of subsets[n]){let pattern=0;for(let i=0;i<s.ts.length;i++)pattern|=bits[s.ts[i]]<<i;if(n===3&&!pattern)continue;
        const top=s.ps.length-minimumCover(s,pattern);let v=-5*top;
        for(let p of s.ps)v+=9-cd[p]-floor[p];if(v>0)needs.push({s,v});}
      for(let mode=0;mode<4;mode++){const usable=needs.slice();usable.sort((a,b)=> mode===0?b.v-a.v||a.s.ps.length-b.s.ps.length:mode===1?b.v/b.s.ps.length-a.v/a.s.ps.length:mode===2?a.s.ps.length-b.s.ps.length||b.v-a.v:b.v-a.v||b.s.ps.length-a.s.ps.length);
        const used=new Uint8Array(66),w=[];let cost=start;
        for(const t of usable){if(t.s.ps.some(i=>used[i]))continue;for(let p of t.s.ps)used[p]=1;w.push(t.s.mask);cost+=t.v;if(cost>D)return w;}
      }
    }
    return null;
  }
  function value(bits,cd,blocks) {
    let v=cd.reduce((a,x)=>a+Math.max(0,4-x),0);
    for(let mask of blocks){const s=shapes[mask];let pat=0;for(let i=0;i<s.ts.length;i++)pat|=bits[s.ts[i]]<<i;
      v-=5*(s.ps.length-minimumCover(s,pat));for(let p of s.ps)v+=9-cd[p]-Math.max(0,4-cd[p]);}
    return v;
  }
return {run(bits,D){let cd=new Int16Array(66);for(let i=0;i<220;i++)if(bits[i])for(let p of tp[i])cd[p]++;let w=packed(bits,cd,D);if(w&&value(bits,cd,w)<=D)throw Error('invalid packing');return w;}};}
function solve11(bits,cap,buildPacking,links11,wit=false){
 const n=11,face=Array.from({length:n},()=>new Uint16Array(n)),positions=[];let ct=0,tt=0;const out=new Uint8Array(220);
 for(let a=0;a<12;a++)for(let b=a+1;b<12;b++)for(let c=b+1;c<12;c++,ct++)if(c===11)positions.push([a,b,ct]);else{let e=+bits[tt++];out[ct]=e;if(e){face[a][b]|=1<<c;face[a][c]|=1<<b;face[b][c]|=1<<a;}}
 let labelled=0,saturated=0,excluded=0,unresolved=[],examples=[],hist=[0,0,0,0,0,0];
 const pack=buildPacking();
 function inspect(link){labelled++;for(let [a,b] of positions)if(!(link[a]>>b&1)&&!(face[a][b]&link[a]&link[b]))return;
 saturated++;for(let [a,b,p] of positions)out[p]=link[a]>>b&1;let w=pack.run(out,4);
 if(w){excluded++;let top=0;for(let x of w){let k=x.toString(2).split('1').length-1;top=Math.max(top,k);}hist[top]++;if(wit)examples.push([labelled,w]);}else{let mask=0n;for(let j=0;j<positions.length;j++){let [a,b]=positions[j];if(link[a]>>b&1)mask|=1n<<BigInt(j);}unresolved.push(mask.toString());}}
 let z=links11(bits,133,cap,inspect);return {nodes:z.nodes,stopped:!!z.stopped,labelled,saturated,excluded,unresolved,hist,examples};
}
if(require.main===module){let fs=require('node:fs'),z=require('node:zlib'),crypto=require('node:crypto'),p=fs.readFileSync(process.argv[2]);if(crypto.createHash('sha1').update('blob '+p.length+'\0').update(p).digest('hex')!=='1be94bd44a2c213b441ecca0fce9752245056c2d')throw Error('input');let data=JSON.parse(z.gunzipSync(p));for(let filename of process.argv.slice(3)){let old=JSON.parse(fs.readFileSync(filename,'utf8'));let result=solve11(data['s11e'+old.parent_edges][old.parent],2500000,buildPacking,links11,true);for(let key of Object.keys(result))if(JSON.stringify(result[key])!==JSON.stringify(old[key]))throw Error('replay mismatch on '+filename+'/'+key);if(result.stopped||result.unresolved.length)throw Error('unresolved');console.log(JSON.stringify({parent:old.parent,edges:old.parent_edges,nodes:result.nodes,saturated:result.saturated}));}}
