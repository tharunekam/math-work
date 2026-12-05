'use strict';
function independentMaximal(bits,cap=5000000,onPositive=()=>{}) {
 const n=11,all=2047,pc=Uint8Array.from({length:2048},(_,i)=>i.toString(2).split('1').length-1);
 const face=Array.from({length:n},()=>new Uint16Array(n)),edges=[],degree=new Uint8Array(n),pairs=[],mine=new Uint16Array(n);let k=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){pairs.push([a,b]);for(let c=b+1;c<n;c++,k++)if(bits[k]==='1'){
 edges.push((1<<a)|(1<<b)|(1<<c));for(let [i,j,x] of [[a,b,c],[a,c,b],[b,c,a]]){face[i][j]|=1<<x;face[j][i]|=1<<x;}degree[a]++;degree[b]++;degree[c]++;}}
 let need=133-edges.length;
 for(let [a,b] of pairs)for(let c=b+1;c<n;c++)if(!(face[a][b]>>c&1)&&!(face[a][b]&face[a][c]&face[b][c])){mine[a]|=(1<<b)|(1<<c);mine[b]|=(1<<a)|(1<<c);mine[c]|=(1<<a)|(1<<b);}
 const ex=[0,0,0,1,3,7,14,23,36,54,75,102,136],maxLeft=Array.from({length:2048},(_,m)=>ex[pc[m]+1]-edges.reduce((a,t)=>a+(+(t===(t&m))),0));
 const opts=Array.from({length:2048},(_,m)=>{let a=[];for(let u=m;;u=(u-1)&m){a.push(u);if(!u)break;}return a.sort((x,y)=>pc[y]-pc[x]);});const which=x=>31-Math.clz32(x&-x);
 let nodes=0,halt=false,count=0;
 function rec(und,fixed,possible,left){
 if(halt)return;if(++nodes>cap){halt=true;return;}if(left<0||left>maxLeft[und])return;
 let w=-1,wsize=1e8,amin=0,amax=0,sumEdge=0,loSum=0;
 const lower=new Uint8Array(11),open=new Uint16Array(11);for(let v=0;v<n;v++)if((und>>v)&1){open[v]=possible[v]&und;sumEdge+=pc[open[v]];let lb=Math.max(0,need-degree[v]-pc[fixed[v]],left-maxLeft[und^(1<<v)],pc[mine[v]&und]);if((mine[v]&und)&~possible[v]||lb>pc[open[v]])return;lower[v]=lb;loSum+=lb;}
 sumEdge/=2;if(left>sumEdge||loSum>2*left)return;
 for(let [i,j] of pairs)if(!(possible[i]>>j&1)&&!(possible[i]&possible[j]&face[i][j]))return;
 if(!und){if(left!==0)return;count++;onPositive(fixed);return;}
 const available=open.slice();let mustDrop=0;for(let x=und;x;x&=x-1){let a=which(x);for(let ys=available[a]&~((2<<a)-1);ys;ys&=ys-1){let b=which(ys);if(!(available[a]>>b&1))continue;let z=available[a]&available[b]&face[a][b]&~((2<<b)-1);if(z){let c=which(z);available[a]&=~((1<<b)|(1<<c));available[b]&=~((1<<a)|(1<<c));available[c]&=~((1<<a)|(1<<b));if(++mustDrop>sumEdge-left)return;}}}
 for(let x=und;x;x&=x-1){let a=which(x),z=pc[open[a]],l=Math.max(lower[a],left-sumEdge+z),h=Math.min(z,left,2*left-loSum+lower[a]);if(l>h)return;let fixedCount=pc[mine[a]&und],options=0;const k=z-fixedCount;for(let i=l;i<=h;i++)if(i>=fixedCount){let q=1;for(let j=1;j<=i-fixedCount;j++)q=q*(k-j+1)/j;options+=q;}
 if(options<wsize||(options===wsize&&degree[a]>degree[w])){w=a;amin=l;amax=h;wsize=options;}}
 let nextU=und^(1<<w),must=mine[w]&und;
 for(let s of opts[open[w]]){let cnt=pc[s];if(cnt>amax)continue;if(cnt<amin)break;if((s&must)!==must)continue;
 const Y=fixed.slice(),A=possible.slice();Y[w]|=s;A[w]=Y[w];for(let x=nextU;x;x&=x-1){let v=which(x);if(s>>v&1){Y[v]|=1<<w;A[v]&=~(face[w][v]&s);}else A[v]&=~(1<<w);}
 rec(nextU,Y,A,left-cnt);if(halt)return;}}
 rec(all,new Uint16Array(n),Uint16Array.from({length:11},(_,i)=>all^(1<<i)),need);return{nodes,halt,count};
}
function evaluatePacking12(bits,w) {
 const {pairs,tri,pOf,shapes,opt}=evaluatePacking12.tables??=(function(){
  let pairs=[],tri=[],pOf=[],shapes=new Map(),opt=new Map;
  for(let i=0;i<12;i++)for(let j=i+1;j<12;j++){pairs.push((1<<i)|(1<<j));for(let k=j+1;k<12;k++)tri.push((1<<i)|(1<<j)|(1<<k));}
  for(let t of tri)pOf.push(pairs.map((p,i)=>(t&p)===p?i:-1).filter(i=>i>=0));
  return{pairs,tri,pOf,shapes,opt};})();
 let cd=new Uint8Array(66);for(let i=0;i<220;i++)if(bits[i])for(let p of pOf[i])cd[p]++;let lower=Array.from(cd).reduce((a,c)=>a+Math.max(0,4-c),0),used=new Set();
 for(let mask of w){let S=shapes.get(mask);if(!S){if(!Number.isInteger(mask)||mask<0||mask>=4096)throw Error('subset');let ps=pairs.map((p,j)=>(p&mask)===p?j:-1).filter(j=>j>=0),ts=tri.map((t,j)=>(t&mask)===t?j:-1).filter(j=>j>=0);if(![3,6,10].includes(ps.length))throw Error('subset size');let tris=ts.map(j=>pOf[j].reduce((a,p)=>a|1<<ps.indexOf(p),0));S={ps,ts,tris};shapes.set(mask,S);}
 let pattern=S.ts.reduce((a,t,j)=>a|bits[t]<<j,0),key=S.ps.length+'/'+pattern,maximum=opt.get(key);
 if(maximum===undefined){maximum=0;for(let a=0;a<(1<<S.ps.length);a++){let z=0;for(let b=a;b;b&=b-1)z++;if(z<=maximum)continue;let ok=true;for(let j=0;j<S.ts.length;j++)if((pattern>>j&1)&&(a&S.tris[j])===S.tris[j]){ok=false;break;}if(ok)maximum=z;}opt.set(key,maximum);}
 lower-=5*maximum;for(let j of S.ps){if(used.has(j))throw Error('pair repeated');used.add(j);lower+=9-cd[j]-Math.max(0,4-cd[j]);}
 }
 return lower;
}
function labelledCollector(bits,callbacks,pack=null){const positions=[];let old=0,k=0,empty=new Uint8Array(220);for(let a=0;a<12;a++)for(let b=a+1;b<12;b++)for(let c=b+1;c<12;c++,k++){if(c===11)positions.push([a,b,k]);else empty[k]=+bits[old++];}
 const found=new Map;function take(adj){let mask=0n;for(let j=0;j<55;j++){let [a,b,k]=positions[j];empty[k]=adj[a]>>b&1;if(empty[k])mask|=1n<<BigInt(j);}let key=mask.toString(16).padStart(14,'0');
 if(found.has(key))throw Error('repeated labelled link');let cert=pack?pack.run(empty,4):callbacks.get(key);if(!cert)throw Error('no required witness at '+key);
 const lower=evaluatePacking12(empty,cert);if(lower<=4)throw Error('incorrect witness');found.set(key,cert);}
 return{take,found};}
function checkAll(raw,packets,expected){const allowed=new Set(expected),seen=new Set;let nodes=0,closures=0,unresolved=[];for(const d of packets){if(d.schema!=='w67-s12-marked100-saturated-links-v1'||d.parent_catalogue!=='43214f9e5be2d6c8032983e64cbd689ed91675a0')throw Error('wrong link packet');for(const r of d.results){if(!allowed.has(r.i)||seen.has(r.i))throw Error('unexpected or duplicate');seen.add(r.i);const bits=Array.from({length:165},(_,j)=>raw[21*r.i+(j>>3)]>>(j&7)&1).join(''),saved=new Map(r.links),bad=new Map(r.unresolved.map(m=>[m,true]));if(saved.size!==r.links.length||bad.size!==r.unresolved.length)throw Error('duplicates');const record=new Map([...saved,...Array.from(bad.keys(),k=>[k,[]])]);let cc=labelledCollector(bits,record),allSeen=new Set,nc=0;const positions=[];for(let a=0;a<11;a++)for(let b=a+1;b<11;b++)positions.push([a,b]);let z=independentMaximal(bits,2500000,link=>{let m=0n;for(let j=0;j<55;j++){const [a,b]=positions[j];if(link[a]>>b&1)m|=1n<<BigInt(j);}let key=m.toString(16).padStart(14,'0');if(allSeen.has(key)||!record.has(key))throw Error('undeclared or repeated link');allSeen.add(key);if(bad.has(key)){unresolved.push([r.i,key]);return;}cc.take(link);nc++;});if(z.halt||z.nodes!==r.nodes||z.count!==record.size||allSeen.size!==record.size||r.saturated!==z.count)throw Error('incomplete enumeration');nodes+=z.nodes;closures+=nc;}}if(seen.size!==allowed.size)throw Error('unprocessed surviving parents');return {parents:seen.size,nodes,saturated:closures+unresolved.length,excluded:closures,unresolved};}
function input(path){const fs=require('node:fs'),zlib=require('node:zlib'),crypto=require('node:crypto'),cp=fs.readFileSync(path);if(crypto.createHash('sha256').update(cp).digest('hex')!=='be3e49af606588d24856ed90975c343d65ac57a4eb0ec3aac9ae7e648ef2f97b')throw Error('wrong joined mask archive');const raw=zlib.gunzipSync(cp);if(crypto.createHash('sha256').update(raw).digest('hex')!=='acdd50c3d11b0fd848348a581af2fdc5e9523e6a6e7a09d94907ef0e68caa38f')throw Error('wrong expanded mask archive');return raw;}
if(require.main===module){const fs=require('node:fs'),raw=input(process.argv[2]),expected=JSON.parse(fs.readFileSync(process.argv[3],'utf8')).pending;console.log(JSON.stringify(checkAll(raw,process.argv.slice(4).map(p=>JSON.parse(fs.readFileSync(p,'utf8'))),expected),null,2));}
