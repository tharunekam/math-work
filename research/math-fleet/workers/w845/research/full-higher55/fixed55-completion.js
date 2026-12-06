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
 for(let a of choices[d])for(let s of [1,-1]){let v=s;raw[0][d]=part[0][d]=s;for(let j=1;j<9;j++){raw[j][d]=a[j];v+=a[j]+cross[j];part[j][d]=v;}if(Math.abs(v)<=1)dfs(d+1);if(nodes>limit)return;}}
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

function affineFrontLayer(all,front,n,H,par,older=[],opt={}){
 const signatures=new Map,cofs=new Map,group1=new Map,group2=new Map;let generated=0,rejectBound=0,proofs=0,queried=0,duplicate=0,win=null;const late=H-n<=5,lead=n-1;
 function sig(id,lag){let z=signatures.get(id+":"+lag);if(z===undefined){z=all[id].map((s,j)=>s.slice(0,Math.floor(lag/(j+1)))).join("|");signatures.set(id+":"+lag,z);}return z;}
 function co(id,lag){let k=sig(id,lag),a=cofs.get(k);if(!a){a=all[id].map((_,j)=>product(all[id],lag,j));cofs.set(k,a);}return a;}
 const tags=Array.from({length:H+1},(_,d)=>Array.from({length:9},(_,i)=>i).filter(i=>d%(i+1)===0));
 for(let z of front){let s=sig(z.j,H-n),q=group1.get(s);if(!q)group1.set(s,q=[]);q.push(z);}
 for(const inp of group1.values()){const a=co(inp[0].j,H-n),opts=[];for(let mask=0;mask<1<<tags[n].length;mask++){const dv=new Int32Array(H-n+1);for(let j=0;j<tags[n].length;j++){let ar=a[tags[n][j]],sg=mask>>j&1?1:-1;for(let i=0;i<dv.length;i++)dv[i]+=sg*ar[i];}opts.push([mask,dv]);}
 for(let z of inp){for(let [mask,dv]of opts){if(Math.abs(z.b[0]+dv[0])>1)continue;const b=new Int32Array(H-n);for(let i=0;i<b.length;i++)b[i]=z.b[i+1]+dv[i+1];let path=z.path+String.fromCharCode(mask);generated++;
 if(n===H){let rows=all[z.j].slice();for(let d=69;d<=H;d++)tags[d].forEach((j,k)=>rows[j]+=path.charCodeAt(d-69)>>k&1?"+":"-");win={rows,coefficients:checkBigInt(rows,H)};return{win,generated};}
 let sig2=sig(z.j,H-n-1),g=group2.get(sig2);if(!g)group2.set(sig2,g={seen:new Set,items:[]});let key=b.join(",");if(g.seen.has(key)){duplicate++;continue;}g.seen.add(key);g.items.push({j:z.j,b,path});}}}
 const alive=[],broadcast=[],imported=new Set,old=older.filter(y=>y.length===H-n),nc=opt.transfer??20;
 for(const g of group2.values()){const a=co(g.items[0].j,H-n-1),m=H-n,V=[],bound=new Int32Array(m);for(let d=n+1;d<=H;d++){for(let j of tags[d]){let v=[];for(let k=d;k<=H;k++)if(a[j][k-d]){v.push([k-n-1,a[j][k-d]]);bound[k-n-1]+=Math.abs(a[j][k-d]);}V.push({v});}if(par[d]){V.push({v:[[d-n-1,1]]});bound[d-n-1]++;}}
 let model=null,preCutCount=0;for(let z of g.items){if(z.b.some((v,j)=>Math.abs(v)>bound[j])){rejectBound++;continue;}if(late){alive.push(z);continue;}
 if(!model){model=relaxationModel({m,V});for(let y of old.slice(0,nc))model.addDirection(y);for(let y of broadcast.slice(0,nc))model.addDirection(y);preCutCount=model.cuts.length;}
 const verdict=model.prove(z.b,opt.sweeps||12);if(verdict===0)alive.push(z);else{proofs++;if(verdict===2)queried++;}}
 if(model){for(let [y]of model.cuts.slice(0,Math.min(12,model.cuts.length))){let k=y.join(",");if(!imported.has(k)&&broadcast.length<240){broadcast.push(y);imported.add(k);}}}}
 const stats={n,prefix:front.length,groups:group1.size,generated,duplicate,rejectBound,proofs,queried,next:alive.length,nextGroups:group2.size};return{win,front:alive,stats,broadcast:broadcast.map(y=>y.slice(1))};}

const fs=require("node:fs"),guide=JSON.parse(fs.readFileSync(process.argv[2],"utf8")).rows,H=136,limit=Number(process.argv[3]||136),file=process.argv[4];
const allData=graftFront(guide,[],68,{allowed:(_,d)=>d>55,limit:Infinity,keep:Infinity});
if(allData.pending||allData.count!==allData.rows.length)throw Error("incomplete initial frontier");
const all=allData.rows,par=product(guide.map((_,j)=>"+".repeat(Math.floor(H/(j+1)))),H).map(v=>v&1);
console.log(JSON.stringify({degree:68,initialRawPrefixes:all.length,rawPrefixNodes:allData.nodes}));
function sig(rows,lag){return rows.map((s,j)=>s.slice(0,Math.floor(lag/(j+1)))).join("|");}
let front=[],last=[],degree=68;
if(file&&fs.existsSync(file)){
 const cp=JSON.parse(fs.readFileSync(file,"utf8"));if(cp.reference!==guide.join("|")||cp.target!==H)throw Error("checkpoint/guide mismatch");degree=cp.degree;front=cp.front;last=cp.directions;
 // A saved checkpoint is trusted input; omit it to replay from the complete initial tree.
}else{
 let small=new Map,partial=[];const counts=[0,0,0];
 for(let j=0;j<all.length;j++){const row=all[j],key=sig(row,54);let model=small.get(key);if(!model){model=relaxationModel(buildTail(row,68,123));small.set(key,model);}
  let b=product(row,H).slice(69),v=model.prove(b.slice(0,55),12);counts[v]++;if(!v)partial.push({j,b,path:""});}
 console.log(JSON.stringify({screenHorizon:123,remaining:partial.length,integerProofCounts:counts.slice(1)}));
 const gr=new Map,full=[0,0,0];for(let item of partial){const key=sig(all[item.j],67),g=gr.get(key)||[];g.push(item);gr.set(key,g);}
 for(let batch of gr.values()){let model=relaxationModel(buildTail(all[batch[0].j],68,H));for(let z of batch){let v=model.prove(z.b,21);full[v]++;if(!v)front.push(z);}}
 console.log(JSON.stringify({screenHorizon:H,remaining:front.length,integerProofCounts:full.slice(1),kernels:gr.size}));
}
function save(){if(!file)return;let path=file+".tmp";fs.writeFileSync(path,JSON.stringify({reference:guide.join("|"),target:H,degree,front:front.map(z=>({j:z.j,b:Array.from(z.b),path:z.path})),directions:last.map(y=>Array.from(y))}));fs.renameSync(path,file);}
save();for(let n=degree+1;n<=Math.min(limit,H)&&front.length;n++){const out=affineFrontLayer(all,front,n,H,par,last,{sweeps:12,transfer:12});if(out.win){console.log(JSON.stringify({status:"positive",target:H,witness:out.win}));process.exit(0);}
 front=out.front;last=out.broadcast;degree=n;console.log(JSON.stringify(out.stats));save();}
console.log(JSON.stringify({status:front.length?"incomplete":"exhausted",degree,remaining:front.length,unrestrictedFirstRow:true,otherRowsFixedThrough:55}));
