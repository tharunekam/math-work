'use strict';
const fs = require('node:fs');
const crypto = require('node:crypto');
function originalRows(){let rs=[];for(let d=1;d<=138;d++)for(let a=0;a+2*d<278;a++)rs.push([-(1+a),-(1+a+d),-(1+a+2*d)]);for(let d=1;d<=17;d++)for(let a=0;a+16*d<278;a++)rs.push(Array.from({length:17},(_,j)=>1+a+j*d));for(let d=1;d<=139;d++)rs.push([-(279-2*d),-(279-d)]);rs.push([-278],[-277],Array.from({length:15},(_,k)=>262+k));return rs}
const fold = ()=>{let rows=originalRows(),seen=new Set(),cl=[],ids=[];for(let i=0;i<rows.length;i++){const row=Array.from(new Set(rows[i].map(l=>Math.sign(l)*Math.min(Math.abs(l),279-Math.abs(l))))).sort((a,b)=>a-b);let k=row.join(',');if(seen.has(k))continue;cl.push(row);seen.add(k);ids.push(i+1)}return{cl,ids}};
function palSearch(input,n,limit=1000000,opt={}){
 const B=Array.from({length:n},(_,i)=>1n<<BigInt(i)), idx=new Map(B.map((b,i)=>[b,i])), ban=B.map(()=>B.map(()=>0n)),single=B.map(()=>0n),pos=[],counts={},mask=B.reduce((a,b)=>a|b,0n);let blue=0n,red=0n;
 for(const c of input){if(c[0]>0)pos.push(c.reduce((m,l)=>m|B[l-1],0n));else{const x=c.map(l=>-l-1);if(x.length===1)blue|=B[x[0]];if(x.length===2){single[x[0]]|=B[x[1]];single[x[1]]|=B[x[0]]}if(x.length===3){for(let i=0;i<3;i++){let a=x[i],b=x[(i+1)%3],d=x[(i+2)%3];ban[a][b]|=B[d];ban[b][a]|=B[d]}}}}
 let nodes=0,leaves=0,max=0,action=[],stopped=false,sol;
 function dfs(r,b,rs,ps){if(++nodes>limit){stopped=true;return}max=Math.max(max,rs.length);
 let m=18,w=-1,opts=0n;for(const i of ps){let v=pos[i]&~b, c=0,h=v;while(h&&c<m){h&=h-1n;c++}if(c<m){w=i;m=c;opts=v;if(!c)break}}
 if(w<0){sol=rs;return true}if(m===0){leaves++;action.push(-w-1);return false}
 action.push(w);counts[m]=(counts[m]||0)+1;
 while(opts){const k=opts&-opts,i=idx.get(k);opts-=k;let nb=b|single[i];for(const j of rs)nb|=ban[i][j];if((r|k)&nb)throw Error('red blue clash');const nx=ps.filter(q=>(k&pos[q])===0n);
 if(dfs(r|k,nb,rs.concat(i),nx))return true;if(stopped)return;b|=k;
 }return false}
 dfs(red,blue,[],pos.map((_,i)=>i));return {nodes,leaves,max,counts,stopped,sol,action,opt}}
function verifyTree(actions){
 const n=139,B=Array.from({length:n},(_,i)=>1n<<BigInt(i)),id=new Map(B.map((b,i)=>[b,i]));const fold=i=>Math.min(i,277-i), bit=i=>B[fold(i)];
 const pos=[],seen=new Set();for(let d=1;d<=17;d++)for(let a=0;a+16*d<278;a++){let m=0n;for(let j=0;j<17;j++)m|=bit(a+j*d);if(!seen.has(m)){pos.push(m);seen.add(m)}}let tail=0n;for(let j=261;j<=275;j++)tail|=bit(j);if(!seen.has(tail))pos.push(tail);
 function physical(i){return [i,277-i]}function thirds(x,y){if(x===y)return [];const a=Math.min(x,y),b=Math.max(x,y);return [2*a-b,2*b-a,...((b-a)%2===0?[(a+b)/2]:[])].filter(z=>z>=0&&z<=278)}
 let off0=bit(276)|bit(277);let unit=B.map(()=>0n),pairs=B.map(()=>B.map(()=>0n));for(let i=0;i<n;i++){let p=physical(i);if(thirds(...p).includes(278))off0|=B[i];
 for(const z of thirds(...p))if(z<278)unit[i]|=bit(z);for(const x of p)for(const z of thirds(278,x))if(z<278)unit[i]|=bit(z);
 for(let j=i+1;j<n;j++){const q=physical(j);for(const x of p)for(const y of q)for(const z of thirds(x,y))if(z<278)pairs[i][j]|=bit(z);pairs[j][i]=pairs[i][j]}}
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(unit[i]&B[j])unit[j]|=B[i];  
 let cursor=0,term=0;function run(rs,off){if(cursor>=actions.length)throw Error('early end');let z=actions[cursor++],key=z<0?-1-z:z;if(!Number.isInteger(key)||!pos[key])throw Error('invalid positive origin');const row=pos[key];if(rs.some(i=>!!(B[i]&row)))throw Error('already satisfied origin');let left=row&~off;if((z<0)!==(left===0n))throw Error('wrong leaf tag at '+cursor);if(!left){term++;return}
 while(left){const b=left&-left,i=id.get(b);left-=b;let no=off|unit[i];for(const j of rs)no|=pairs[i][j];if(no&b)throw Error('forbidden pick at '+cursor);run([i,...rs],no);off|=b}
 }
 run([],off0);if(cursor!==actions.length)throw Error('unconsumed proof tail');return {consumed:cursor,closed:term,originalPositiveGeometries:pos.length,initialBlue:Array.from({length:n},(_,i)=>i).filter(i=>(off0&B[i])!==0n)}
}
const {cl} = fold();
const r = palSearch(cl, 139, 1800000);
if(r.stopped || r.sol || !r.action.length) throw Error('incomplete tree');
const b = Buffer.alloc(2*r.action.length);
r.action.forEach((v,i)=>b.writeInt16LE(v,2*i));
const digest=crypto.createHash('sha256').update(b).digest('hex');
const receipt=JSON.parse(fs.readFileSync(__dirname+'/native-receipt.json'));
if(digest!==receipt.sha256) throw Error('tape checksum');
const checked=verifyTree(r.action);
if(checked.consumed!==receipt.consumed || checked.closed!==receipt.closed) throw Error('independent replay failed');
const witness=new Set(receipt.example.red);
const witnessed=(v)=>v>=0 && v<278 && witness.has(v);
if(!Array.from({length:278},(_,i)=>i).every(i=>witnessed(i)===witnessed(277-i)))throw Error('reflection');
const pure=originalRows().slice(0,-142);
if(witness.size!==40 || !pure.every(c=>c.some(l=>(l>0)===witnessed(Math.abs(l)-1))) || witnessed(277)||witnessed(276)||!Array.from({length:15},(_,k)=>261+k).some(witnessed)) throw Error('Ahmed original hypotheses');
const ds=Array.from({length:139},(_,i)=>i+1).filter(d=>witnessed(278-2*d)&&witnessed(278-d));
if(ds.join()!==receipt.example.witnessDifferences.join())throw Error('published coloring endpoints');
if(process.argv[2])fs.writeFileSync(process.argv[2],b);
console.log(JSON.stringify({folded:cl.length,sha256:digest, ...checked,exampleDifferences:ds}));
