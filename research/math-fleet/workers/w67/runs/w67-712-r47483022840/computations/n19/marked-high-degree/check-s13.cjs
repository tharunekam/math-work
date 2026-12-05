function screenCore(bits){const n=11,N=1<<n,pc=new Uint8Array(N),idx=v=>31-Math.clz32(v&-v);for(let i=1;i<N;i++)pc[i]=pc[i&(i-1)]+1;let f=[],p=new Int8Array(n*n).fill(-1),E=[],CI=0,code=[],degs=new Uint8Array(n),pairs=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){p[a*n+b]=p[b*n+a]=pairs.length;pairs.push([a,b,(1<<a)|(1<<b)]);}code=new Uint8Array(pairs.length);for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,CI++)if(bits[CI]==='1'){let tr=[p[a*n+b],p[a*n+c],p[b*n+c]];for(let e of tr)code[e]++;f.push(tr);degs[a]++;degs[b]++;degs[c]++;}let cap=f.length-94;if(Math.min(...code)<3)return[];let globalHigh=[];for(let u=0;u<N;u++)if(pc[u]===5){let ok=true;for(let e=0;e<pairs.length;e++)if((u&pairs[e][2])===pairs[e][2]&&code[e]<5){ok=false;break;}if(ok)globalHigh.push(u);}if(!globalHigh.length)return[];let out=[];for(let s=0;s<N;s++)if(pc[s]===cap){let G=new Int16Array(n),tight=new Uint8Array(pairs.length),max=new Uint8Array(pairs.length),active=0,ok=true;for(let k=0;k<pairs.length;k++){let[a,b,h]=pairs[k];max[k]=code[k]+((h&s)===h?1:2);if(max[k]<5){ok=false;break;}if(max[k]===5){active|=h;G[a]|=1<<b;G[b]|=1<<a;tight[k]=1;}}if(!ok)continue;for(let [a,b,c] of f)if((tight[a]&&max[b]+max[c]<14)||(tight[b]&&max[a]+max[c]<14)||(tight[c]&&max[a]+max[b]<14)){ok=false;break;}if(!ok)continue;
let high=0;for(let U of globalHigh){if(U&active)continue;let valid=true;for(let e=0;e<pairs.length;e++)if((U&pairs[e][2])===pairs[e][2]&&max[e]<7){valid=false;break;}if(valid)high++;}if(high)out.push({s,active,high});
}return out;}
function linksN(n,bits,target,floor,cap=1000000){
const mask=(1<<n)-1,pc=new Uint8Array(1<<n),id=x=>31-Math.clz32(x&-x),finite=[0,0,0,1,3,7,14,23,36,54,75,102,136];for(let i=1;i<=mask;i++)pc[i]=pc[i&(i-1)]+1;let face=Array.from({length:n},()=>new Uint16Array(n)),deg=new Int8Array(n),es=[],pairs=[];let at=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){pairs.push([i,j]);for(let k=j+1;k<n;k++,at++)if(bits[at]==='1'){es.push((1<<i)|(1<<j)|(1<<k));deg[i]++;deg[j]++;deg[k]++;for(let [a,b,c]of [[i,j,k],[i,k,j],[j,k,i]]){face[a][b]|=1<<c;face[b][a]|=1<<c;}}}
let p=es.length,wanted=target-p,req=new Uint16Array(n),lower=Array.from(deg,d=>Math.max(n-7,floor-d));
for(let [i,j]of pairs){const d=pc[face[i][j]];if(d<n-8)return{qualifies:false,nodes:0,links:[]};if(d===n-8){req[i]|=1<<j;req[j]|=1<<i;}}
for(let [i,j] of pairs)if(req[i]&(1<<j)&&req[i]&req[j]&face[i][j])return{qualifies:true,nodes:0,links:[],stopped:false};
const subs=new Uint8Array(1<<n);for(let U=1;U<=mask;U++){let k=id(U),W=U&(U-1),d=0;for(let y=W;y;y&=y-1)d+=pc[face[k][id(y)]&W];subs[U]=subs[W]+d/2;}
let C=Array.from({length:n+1},()=>Array(n+1).fill(0));for(let i=0;i<=n;i++){C[i][0]=C[i][i]=1;for(let j=1;j<i;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];}
const pl=pairs.map(([i,j])=>target-finite[n-1]-deg[i]-deg[j]+pc[face[i][j]]);let nodes=0,stopped=false,links=[];function dfs(U,linksOf,allowed,used){if(stopped)return;if(++nodes>cap){stopped=true;return;}let left=wanted-used,r=pc[U];if(left+subs[U]>finite[r+1]&&r+1<finite.length)return;if(!U){if(left===0){let m=0n;for(let t=0;t<pairs.length;t++){let[a,b]=pairs[t];if(linksOf[a]&(1<<b))m|=1n<<BigInt(t);}links.push(m.toString());}return;}let lows=lower.slice(),hi=new Int8Array(n),d=new Int8Array(n),av=new Uint16Array(n);for(let i=0;i<n;i++){d[i]=pc[linksOf[i]];av[i]=U&(1<<i)?U&allowed[i]:0;hi[i]=d[i]+pc[av[i]];if(req[i]&U&~allowed[i]&&(U&(1<<i)))return;}for(let j=0;j<pairs.length;j++){let[a,b]=pairs[j],L=pl[j],sel=(linksOf[a]>>b)&1;if((U&(1<<a))&&(U&(1<<b))){let v=left+subs[U^(1<<a)^(1<<b)]-finite[r-1]+d[a]+d[b];L=Math.max(L,v);}if(hi[a]+hi[b]-sel<L)return;lows[a]=Math.max(lows[a],L+sel-hi[b]);lows[b]=Math.max(lows[b],L+sel-hi[a]);}
let suma=0,suml=0;for(let bs=U;bs;bs&=bs-1){let i=id(bs),local=left+subs[U^(1<<i)]-finite[r];lows[i]=Math.max(lows[i],local+d[i],d[i]+pc[req[i]&U]);let l=Math.max(0,lows[i]-d[i]),a=pc[av[i]];if(l>a)return;suml+=l;suma+=a;}if(2*left<suml||2*left>suma)return;
let budget=suma/2-left;if(budget<r*(r-1)/6){let a=av.slice();for(let ss=U;ss;ss&=ss-1){let i=id(ss);for(let js=a[i]&~((2<<i)-1);js;js&=js-1){let j=id(js);if(!(a[i]&(1<<j)))continue;let ks=a[i]&a[j]&face[i][j]&~((2<<j)-1);if(!ks)continue;if(--budget<0)return;let k=id(ks);a[i]&=~((1<<j)|(1<<k));a[j]&=~((1<<i)|(1<<k));a[k]&=~((1<<i)|(1<<j));}}}
let best=-1,bl=0,bh=0,width=1e12;
for(let bs=U;bs;bs&=bs-1){let i=id(bs),a=pc[av[i]],must=pc[req[i]&U],l=Math.max(0,lows[i]-d[i]),mn=Math.max(l,left-(suma/2-a)),mx=Math.min(a,left,2*left-suml+l);if(mn>mx)return;let ways=0;for(let s=mn;s<=mx;s++)ways+=C[a-must][s-must]??0;if(ways<width){width=ways;best=i;bl=mn;bh=mx;}}let W=U^(1<<best),ms=req[best]&W,fr=av[best]&~ms,sub=fr;for(;;){let sel=sub|ms,k=pc[sel];if(k>=bl&&k<=bh){const y=linksOf.slice(),a=allowed.slice();y[best]|=sel;for(let bs=sel;bs;bs&=bs-1){let j=id(bs);y[j]|=1<<best;a[j]&=~(face[best][j]&sel);}dfs(W,y,a,used+k);if(stopped)return;}if(!sub)break;sub=(sub-1)&fr;}
}dfs(mask,new Uint16Array(n),Uint16Array.from({length:n},(_,i)=>mask^(1<<i)),0);return{qualifies:true,nodes,links,stopped};}
function verifyFrontier(q){
 const result={sizes:{},final_cases:[],labelled_members:[],source_checks:[],unordered_link_pairs:0,independent_intersections:0};
 for(const [key,n] of [['s11e101',2732],['s11e102',40]]){
  const list=q[key]; if(list.length!==n)throw Error('incomplete rank catalogue');
  let remaining=0,cases=0,universe=0;
  for(let i=0;i<list.length;i++){const bits=list[i];if(bits.length!==165||bits.split('1').length-1!==Number(key.slice(-3)))throw Error('bad mask');
   const possible=screenCore(bits);universe+=key==='s11e101'?330:165;
   result.source_checks.push([key,i,possible.map(z=>z.s)]);if(!possible.length)continue;remaining++;cases+=possible.length;
   const legal=linksN(11,bits,133,31,5000000);if(!legal.qualifies||legal.stopped)throw Error('link-screen coverage');
   const masks=legal.links.map(BigInt),pairs=[];
   for(let a=0;a<11;a++)for(let b=a+1;b<11;b++)pairs.push([a,b]);
   result.labelled_members.push({key,index:i,nodes:legal.nodes,link_masks:legal.links});
   for(const {s} of possible){let restriction=0n;
    for(let j=0;j<55;j++){const [a,b]=pairs[j];if((s>>a&1)&&(s>>b&1))restriction|=1n<<BigInt(j);}
    let pairsChecked=0,possiblePair=0;
    for(let a=0;a<masks.length;a++)for(let b=a;b<masks.length;b++){pairsChecked++;if((masks[a]&masks[b]&restriction)===0n)possiblePair++;}
    result.unordered_link_pairs+=pairsChecked;result.independent_intersections+=possiblePair;
    result.final_cases.push({key,index:i,S:s,links:masks.length,pairs_checked:pairsChecked,independent_intersections:possiblePair});
   }
  }
  result.sizes[key]={catalogue:n,possible_rooted_subsets:universe,surviving_cores:remaining,surviving_subsets:cases};
 }
 if(result.final_cases.length!==16||result.unordered_link_pairs!==19660||result.independent_intersections!==0)throw Error('closure');
 return result;
}
if(require.main===module){const fs=require('node:fs'),zlib=require('node:zlib'),crypto=require('node:crypto');const b=fs.readFileSync(process.argv[2]);const git=crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex');if(git!=='1be94bd44a2c213b441ecca0fce9752245056c2d')throw Error('unrecognized source');const report=verifyFrontier(JSON.parse(zlib.gunzipSync(b)));fs.writeFileSync(process.argv[3],JSON.stringify(report)+'\n');console.log(JSON.stringify({sizes:report.sizes,last16:report.final_cases.length,unordered:report.unordered_link_pairs,remaining:report.independent_intersections}));}
