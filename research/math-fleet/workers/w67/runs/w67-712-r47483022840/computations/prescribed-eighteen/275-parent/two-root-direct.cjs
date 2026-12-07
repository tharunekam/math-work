function verifyRegularTwo(words,tsv,rows,start=0,end=Infinity){
 const flags=tsv.trimEnd().split('\n').map(x=>x.split('\t')).filter(x=>x[7]);
 const tri=[],pc=new Uint8Array(32768),idx=x=>31-Math.clz32(x);
 for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)for(let c=b+1;c<15;c++)tri.push(1<<a|1<<b|1<<c);
 for(let i=1;i<32768;i++)pc[i]=pc[i>>1]+(i&1);
 const data=words.map(w=>{const G=tri.filter((_,i)=>w[i]==='1'),L=Array.from({length:15},()=>new Uint16Array(15));for(const t of G)for(let m=t;m;m&=m-1){const a=m&-m,b=(t^a)&-(t^a),c=t^a^b;L[idx(a)][idx(b)]|=c;L[idx(a)][idx(c)]|=b;}return {G,L};});
 const totals={flags:0,layouts:0,xsets:0,holeChoices:0,pairCount:0,subsetsChecked:0,compatible:0},hits=[];
 for(let k=start;k<Math.min(end,flags.length);k++){const x=flags[k],o=+x[0],v=+x[1],T=+x[2],h=+x[3],{L}=data[o],W=32767^1<<v;
 const fs=[...new Set(rows.filter(r=>r[4]===2&&r[7]===21&&r[3]===h&&r[6]===275).map(r=>r[2]))];
 let H=0;for(let m=T;m;m&=m-1){const a=m&-m;for(let n=(m^a)&L[v][idx(a)];n;n&=n-1){if(H)throw Error('more than one hole');H=a|(n&-n);}}
 if(Number(!!H)!==h)throw Error('hole mismatch');
 totals.flags++;for(let S=W;S;S=(S-1)&W){if(pc[S]!==7)continue;totals.layouts++;const Y=W^S,I=S&T,J=S&~T;
 const XX=Y&~T;if(fs.every(f=>pc[XX]<f))continue;
 for(let X=XX;X;X=(X-1)&XX){const f=pc[X];if(!fs.includes(f))continue;totals.xsets++;
 for(const D of H&&(H&S)===H?[0,H]:[0]){const d=Number(!!D),Hextra=H^D;
 if(Hextra&J)continue;const flexible=I&~Hextra,rigid=S^flexible;totals.holeChoices++;
 const E=[],B=[];for(let p=Y;p;p&=p-1){const a=p&-p;for(let n=p^a;n;n&=n-1){const b=n&-n,e=a|b,base=L[idx(a)][idx(b)];if(base&rigid)continue;if((e&X)===e&&(base&1<<v))continue;E.push(e);B.push(base&flexible);}}
 const need=10-f-d;if(E.length<need)continue;totals.pairCount++;
 for(let mask=1;mask<2**E.length;mask++){let n=mask,selected=[];while(n){const low=n&-n;selected.push(idx(low));n^=low;}if(selected.length<need)continue;totals.subsetsChecked++;let demand=0,possible=true;for(let ss=flexible;ss;ss&=ss-1){const bit=ss&-ss;let common=Y,touched=false;for(const k of selected)if(B[k]&bit){common&=E[k];touched=true;}if(!touched)continue;demand++;if(!common||demand>selected.length-need){possible=false;break;}}if(possible){totals.compatible++;hits.push([k,S,X,D,mask]);}}
 }}}}return {totals,hits};}
const fs=require('node:fs'),path=require('node:path');
const words=fs.readFileSync(path.join(__dirname,'ordinary275.txt'),'utf8').trim().split(/\s+/);
const flags=fs.readFileSync(path.join(__dirname,'../../prescribed-seventeen/mark14-equality/flags-275.tsv'),'utf8');
const rows=JSON.parse(fs.readFileSync(path.join(__dirname,'two-root-rows.json'),'utf8'));
const r=verifyRegularTwo(words,flags,rows);if(r.hits.length||r.totals.flags!==645||r.totals.xsets!==686820)throw Error('two-root screen');console.log(JSON.stringify(r.totals));
