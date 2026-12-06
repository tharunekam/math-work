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


const fs=require("node:fs");const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8")).rows;
const H=137;if(input.length!==9||input.some((w,j)=>w.length!==Math.floor(68/(j+1))||/[^+-]/.test(w)))throw Error("input");checkBigInt(input,68);
let prev=[{j:0,b:product(input,H).slice(69),path:""}],older=[],counts=[];
const parity=product(Array.from({length:9},(_,j)=>"+".repeat(Math.floor(H/(j+1)))),H).map(t=>t&1);
for(let d=69;d<=H&&prev.length;d++){const q=affineFrontLayer([input],prev,d,H,parity,older,{sweeps:12,transfer:16});if(q.win)throw Error("positive "+JSON.stringify(q.win));counts.push(q.stats);prev=q.front;older=q.broadcast;}
console.log(JSON.stringify({horizon:H,last_degree:counts.at(-1).n,remaining:prev.length,counts}));
