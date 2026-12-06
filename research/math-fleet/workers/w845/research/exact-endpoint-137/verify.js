"use strict";

// A word contains the signs of its positive indices, with constant coefficient one.
function product(words, horizon, omit = -1) {
  let coefficients = Array(horizon + 1).fill(0);
  coefficients[0] = 1;
  for (let i = 0; i < words.length; ++i) {
    if (i === omit) continue;
    const next = coefficients.slice(), weight = i + 1;
    for (let j = 1; j <= words[i].length && j * weight <= horizon; ++j) {
      const sign = words[i][j - 1] === "+" ? 1 : -1;
      for (let d = j * weight; d <= horizon; ++d) {
        next[d] += sign * coefficients[d - j * weight];
        if (!Number.isSafeInteger(next[d])) throw Error("integer overflow");
      }
    }
    coefficients = next;
  }
  return coefficients;
}
function checkBigInt(words, horizon) {
  let a = [1n, ...Array(horizon).fill(0n)];
  for (let w = 1; w <= 9; ++w) {
    const b = a.slice();
    if (words[w - 1].length < Math.floor(horizon / w)) throw Error("incomplete row");
    for (let d = w; d <= horizon; d += w) {
      const sign = words[w - 1][d / w - 1];
      if (sign !== "+" && sign !== "-") throw Error("invalid sign");
      for (let k = d; k <= horizon; ++k) b[k] += (sign === "+" ? 1n : -1n) * a[k - d];
    }
    a = b;
  }
  return a.map(v => {
    if (v < -1n || v > 1n) throw Error("nonflat product");
    return Number(v);
  });
}

function graftFront(ref,donors,h,opt={}){
 const allowed=opt.allowed||((w,d)=>donors.some(row=>row[w-1][d/w-1]!==ref[w-1][d/w-1])),raw=Array.from({length:9},()=>new Int8Array(h+1)),part=Array.from({length:9},()=>new Int32Array(h+1));for(let j=0;j<9;j++)raw[j][0]=part[j][0]=1;
 const choices=[[]];for(let d=1;d<=h;d++){let tags=[],stand=new Int8Array(9);for(let w=2;w<=9;w++)if(d%w===0){stand[w-1]=ref[w-1][d/w-1]==="+"?1:-1;if(allowed(w,d))tags.push(w-1);}
 let opts=[];for(let m=0;m<1<<tags.length;m++){const a=stand.slice();tags.forEach((j,k)=>a[j]=m>>k&1?1:-1);opts.push(a);}choices[d]=opts;}
 const rows=[],out=[],limit=opt.limit||5e6;let nodes=0,count=0;function dfs(d){if(++nodes>limit)return;if(d>h){count++;const r=raw.map((z,j)=>Array.from({length:Math.floor(h/(j+1))},(_,k)=>z[(k+1)*(j+1)]===1?"+":"-").join(""));if(opt.apply)opt.apply(r);else if(rows.length<(opt.keep||5000))rows.push(r);return;}
 let cross=new Int32Array(9);for(let i=1;i<9;i++)for(let e=i+1;e<d;e+=i+1)cross[i]+=raw[i][e]*part[i-1][d-e];
 for(let a of choices[d])for(let s of d<=(opt.fixedFirst||0)?[ref[0][d-1]==="+"?1:-1]:[1,-1]){let v=s;raw[0][d]=part[0][d]=s;for(let j=1;j<9;j++){raw[j][d]=a[j];v+=a[j]+cross[j];part[j][d]=v;}if(Math.abs(v)<=1)dfs(d+1);if(nodes>limit)return;}}
 dfs(1);return{count,nodes,rows,pending:nodes>limit};}


function buildTail(rows,f,H,caps=Array(9).fill(Infinity)){
 if(2*(f+1)<=H)throw Error('nonlinear cut');const low=rows.map((s,i)=>s.slice(0,Math.min(caps[i],Math.floor(f/(i+1))))),A=product(low,H),co=low.map((_,j)=>product(low,H-f-1,j)),m=H-f,V=[],group=Array.from({length:m},()=>[]),par=new Uint8Array(m);const b=A.slice(f+1);
 for(let d=f+1;d<=H;d++)for(let j=0;j<9;j++)if(!(d%(j+1))&&d/(j+1)<=caps[j]){let v=[];for(let k=d;k<=H;k++)if(co[j][k-d])v.push([k-f-1,co[j][k-d]]);group[d-f-1].push(V.length);V.push({j,d,v});}for(let n=0;n<m;n++)par[n]=b[n]&1;for(let a of V)for(let[n,q]of a.v)par[n]^=q&1;
 const count=V.length;for(let i=0;i<m;i++)if(par[i])V.push({j:-1,d:f+i+1,v:[[i,-1]]});return{low,f,H,m,V,group,par,b,count,caps};}

function relaxationModel(T){
 const cols=T.V.map(t=>{const c=new Int16Array(T.m);for(let [i,a]of t.v){if(!Number.isSafeInteger(a)||Math.abs(a)>32767)throw Error("column out of range");c[i]=a;}return c;}),m=T.m,mat=Array.from({length:m},()=>new Float64Array(m));
 for(let c of cols)for(let i=0;i<m;i++)if(c[i])for(let j=0;j<=i;j++)mat[i][j]+=c[i]*c[j];
 for(let i=0;i<m;i++)for(let j=0;j<=i;j++){let f=mat[i][j]+(i===j?.012:0);for(let k=0;k<j;k++)f-=mat[i][k]*mat[j][k];mat[i][j]=i===j?Math.sqrt(f):f/mat[j][j];}
 function white(b){const w=Float64Array.from(b);for(let i=0;i<m;i++){for(let k=0;k<i;k++)w[i]-=mat[i][k]*w[k];w[i]/=mat[i][i];}return w;}
 const a=cols.map(white),norm=a.map(v=>v.reduce((s,x)=>s+x*x,0)),cuts=[];
 function bad(b){for(let j=0;j<cuts.length;j++){const [y,bound]=cuts[j];let z=0;for(let i=0;i<m;i++)z+=b[i]*y[i];if(Math.abs(z)>bound){if(j>12){let q=cuts[j];cuts.splice(j,1);cuts.unshift(q);}return true;}}return false;}
 function prove(b,sweeps=12,query=1){if(bad(b))return 1;
 let v=white(b),x=new Float64Array(a.length);
 function certificate(){let y=v.slice(),mag=0;for(let i=m-1;i>=0;i--){for(let j=i+1;j<m;j++)y[i]-=mat[j][i]*y[j];y[i]/=mat[i][i];mag=Math.max(mag,Math.abs(y[i]));}if(mag<1e-7)return false;const q=Int16Array.from(y,t=>Math.round(1000*t/mag));let z=0,bd=0;for(let i=0;i<m;i++)z+=b[i]*q[i];for(let c of cols){let r=0;for(let i=0;i<m;i++)r+=q[i]*c[i];bd+=Math.abs(r);}if(Math.abs(z)>bd){if(cuts.length>=500)cuts.splice(320,80);cuts.unshift([q,bd]);return true;}return false;}
 if(certificate())return 2;if(!query)return 0;
 for(let t=0;t<sweeps;t++){for(let k=0;k<a.length;k++){const j=t&1?k:a.length-k-1,c=a[j];let q=0;for(let i=0;i<m;i++)q+=v[i]*c[i];const s=Math.max(-1,Math.min(1,x[j]-q/norm[j])),delta=s-x[j];if(Math.abs(delta)<1e-8)continue;x[j]=s;for(let i=0;i<m;i++)v[i]+=delta*c[i];}
   if(t%3===2){let sum=0;for(let n of v)sum+=n*n;if(sum<1e-9)return 0;if(certificate())return 2;}}
 return 0;}
 function addDirection(y){let bd=0;for(let c of cols){let t=0;for(let i=0;i<m;i++)t+=c[i]*y[i];bd+=Math.abs(t);}cuts.push([y,bd]);}return{prove,bad,cuts,white,addDirection};}

function panels(rows,H,L,order=3){
 let cos=rows.map((_,j)=>product(rows,L-1,j)),p=product(rows.map((_,j)=>"+".repeat(Math.floor(H/(j+1)))),H).map(x=>x&1),pan=[],rad=1<<order,mask=rad-1;
 for(let n=1;n<=H;n++){let l=Math.min(L,H-n+1),size=rad**l,lo=0;for(let i=0;i<l;i++)lo+=rad**i;let cols=[],bias=Int16Array.from({length:l},(_,i)=>-p[n+i]);
 for(let i=0;i<l;i++){for(let j=0;j<9;j++)if((n+i)%(j+1)===0){let v=0;for(let k=i;k<l;k++){bias[k]+=cos[j][k-i];v+=(cos[j][k-i]&mask)*rad**k;}cols.push(v);}if(p[n+i])cols.push(mask*rad**i);}
 let st=new Uint8Array(size),list=new Uint32Array(size),count=1;st[0]=1;for(let v of cols){let prev=count;for(let i=0;i<prev;i++){let x=list[i],ax=x^v,cy=x&v,cc=(cy&lo)<<1,y=ax^cc;for(let b=1;b<order-1;b++){cc=((cy|ax&cc)&(lo<<b))<<1;y^=cc;}if(!st[y]){st[y]=1;list[count++]=y;}}if(count===size)break;}
 const packed=new Uint8Array(Math.ceil(size/8));for(let i=0;i<count;i++){let v=list[i];packed[v>>3]|=1<<(v&7);}pan[n]={bias,packed,count,size,shift:order,mask,rad};
 }
 return{p,pan,test(n,B){if(n>H)return true;let {bias,bits,packed,l,rad,mask}=pan[n],x=0;for(let i=bias.length-1;i>=0;i--){let y=bias[i]+B[i];if(y&1)throw Error("panel parity");x=x*rad+((y/2)&mask);}return !!(packed[x>>3]>>(x&7)&1);}};
}function exactEndpoint(seed,fixed=60){
 const rows=seed.rows,render=(s,l)=>s.map((u,j)=>u.slice(0,Math.floor(l/(j+1)))).join("|"),co=(r,l)=>r.map((_,j)=>product(r,l,j)),tags=Array.from({length:138},(_,n)=>Array.from({length:9},(_,j)=>j).filter(j=>n%(j+1)===0)),oracle=panels(rows,136,6,3),low=graftFront(rows,[],68,{fixedFirst:fixed,allowed:(_w,d)=>d>fixed,keep:50000,limit:2000000});
 if(low.pending||low.count!==low.rows.length)throw Error("prefix catalogue incomplete");
 let all=low.rows,front=[],stats=[],cuts=[];for(let j=0;j<all.length;j++){let r=all[j],a=product(r,137),b=a.slice(69,137);if(!oracle.test(69,b))continue;let T=buildTail(r,68,136),z=relaxationModel(T);for(let y of cuts.slice(0,8))z.addDirection(y);let t=z.prove(b,21);if(t===0)front.push({b,e:a[137],j});else if(t===2){cuts.unshift(z.cuts[0][0]);if(cuts.length>8)cuts.pop();}}
 let rootOpen=front.length;cuts=[];
 for(let d=69;d<=136&&front.length;d++){let sets=new Map,groups=new Map,hints=[];for(let z of front){let key=render(all[z.j],137-d);if(!groups.has(key))groups.set(key,{r:all[z.j],v:[]});groups.get(key).v.push(z);}
 for(let {r,v}of groups.values()){let C=co(r,137-d),js=tags[d],opts=Array.from({length:1<<js.length},(_,m)=>Array.from({length:138-d},(_,k)=>js.reduce((x,j,i)=>x+((m>>i&1)?1:-1)*C[j][k],0)));
 let nk=render(r,136-d);if(!sets.has(nk))sets.set(nk,{r,items:new Map});let it=sets.get(nk).items;
 for(let z of v)for(let dv of opts){if(Math.abs(z.b[0]+dv[0])>1)continue;let b=z.b.slice(1).map((x,i)=>x+dv[i+1]),e=z.e+dv[dv.length-1];if(!oracle.test(d+1,b))continue;let key=b.join(",")+"|"+e;if(!it.has(key))it.set(key,{b,e,j:z.j});}}
 front=[];for(let {r,items}of sets.values()){let m=136-d;if(m<5){front.push(...items.values());continue;}let C=co(r,m-1),V=[],bd=new Int32Array(m);for(let n=0;n<m;n++){for(let j of tags[d+1+n]){let v=[];for(let i=n;i<m;i++){let f=C[j][i-n];if(f){v.push([i,f]);bd[i]+=Math.abs(f);}}V.push({v});}if(oracle.p[d+1+n]){V.push({v:[[n,1]]});bd[n]++;}}
 let mod=null;for(let z of items.values()){if(z.b.some((x,i)=>Math.abs(x)>bd[i]))continue;if(!mod){mod=relaxationModel({m,V});for(let y of cuts.slice(0,10))if(y.length===m)mod.addDirection(y);}
 if(!mod.prove(z.b,12))front.push(z);}
 if(mod)for(let [y]of mod.cuts.slice(0,8))if(hints.length<30)hints.push(y.slice(1));}cuts=hints;stats.push([d,front.length]);}
 const offsets=[...new Set(front.map(z=>z.e))].sort((a,b)=>a-b),values=[...new Set(offsets.flatMap(e=>[e-1,e+1]))].sort((a,b)=>a-b);return{fixed,raw68:all.length,rootOpen,stats,offsets,values};}

function checkLower(seed,witnesses){
 let out=[];for(let [key,rows]of Object.entries(witnesses)){let a=[1n,...Array(137).fill(0n)];if(rows.length!==9)throw Error("nine rows required");for(let w=1;w<=9;w++){let s=rows[w-1],f=Math.floor(128/w);if(s.length!==Math.floor(137/w)||/[^+-]/.test(s)||s.slice(0,f)!==seed.rows[w-1].slice(0,f))throw Error("invalid witness");let old=a;a=a.slice();for(let i=0;i<s.length;i++)for(let k=(i+1)*w;k<=137;k++)a[k]+=(s[i]==="+"?1n:-1n)*old[k-(i+1)*w];}if(a.slice(0,137).some(v=>v< -1n||v>1n)||a[137]!==BigInt(key))throw Error("incorrect endpoint");out.push(Number(key));}return out.sort((a,b)=>a-b);}
if(require.main===module){const fs=require("fs"),path=require("path");function file(s){return JSON.parse(fs.readFileSync(path.join(__dirname,s),"utf8"));}const seed=file("record136.json"),upper=exactEndpoint(seed,60),lower=checkLower(seed,file("attaining-words.json"));if(String(lower)!==String(upper.values))throw Error("upper/lower disagreement");console.log(JSON.stringify({upper,lower},null,2));}
