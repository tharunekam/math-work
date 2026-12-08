import {field7} from './nineteen-line-projections.mjs';

// Exact Klein-orbit, old-pin, true hue and parallelogram identities.
export function supportEquations(C,B,caps){
 const F=field7(),m=x=>(x%7+7)%7,bal=x=>x>3?x-7:x,sg=x=>x<0?-1:1;
 const ids=new Map(),res=[0],x=[],y=[],h0=Array(7).fill(-1),ds=[0,1,4,5,2,3,6],fvars=[],atres=[];
 function variable(key,val){if(!ids.has(key)){ids.set(key,res.length);res.push(m(val))}return ids.get(key)}
 const a=variable('pin',0);x[0]=a;y[0]=0;
 for(let i=1;i<C.length;i++){const u=bal(C[i]%7),v=bal(Math.floor(C[i]/7)),h=F.norm(C[i]);
  if(B[h]===2&&u){x[i]=sg(u)*variable('xh'+h,Math.abs(u));y[i]=v?sg(v)*variable('yh'+h,Math.abs(v)):variable('y'+i,0);if(h0[h]<0)h0[h]=i}
  else{x[i]=u?variable('x'+i,u):(!caps[C[i]]||B[h]===1?0:variable('x'+i,0));y[i]=B[h]===1?sg(v)*variable('ys'+h,Math.abs(v)):variable('y'+i,v)}
 }
 const mid=new Map(),rv=[],meta=[];function mono(i,j){
  if(!i||!j)return [0,0];let u=Math.abs(i),v=Math.abs(j);if(u>v)[u,v]=[v,u];const key=u*256+v;
  if(!mid.has(key)){mid.set(key,rv.length);meta.push([u,v]);rv.push(m(res[u]*res[v]))}return [mid.get(key),sg(i)*sg(j)]}
 function valVar(h,q){const key=h*3+q;if(!fvars[key]){fvars[key]=[rv.length,1];meta.push(null);rv.push(h)}return fvars[key]}
 function term(t,u,v,c=1){if(!u||!v)return;let [k,sgn]=mono(u,v);t.push([k,c*sgn])}
 function normTerms(t,i,j){for(let w of [x,y]){term(t,w[i],w[i]);term(t,w[j],w[j]);term(t,w[i],w[j],-2)}}
 const clauseLists=[],forces=[],seen=Array(7).fill(false);
 for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){
  const h=F.norm(F.sub(C[i],C[j])),t=[];normTerms(t,i,j);
  if(B[h]===1){forces.push(t.concat([[valVar(h,0)[0],-1]]));continue}
  if(B[h]!==2)continue;
  if(h0[h]>=0){const k=h0[h];term(t,a,a,-1);term(t,x[k],x[k],-1);term(t,y[k],y[k],-1);
   const A=t.slice(),B2=t.slice();term(A,a,x[k],2);term(B2,a,x[k],-2);clauseLists.push([A,B2]);
  }else if(!seen[h]){seen[h]=true;forces.push(t.concat([[valVar(h,0)[0],-1]]))}
  else{clauseLists.push([t.concat([[valVar(h,0)[0],-1]]),t.concat([[valVar(h,1)[0],-1]])])}
 }
 const ix=Array(49).fill(-1);C.forEach((u,i)=>ix[u]=i);
 for(let z=0;z<C.length;z++)for(let i=z+1;i<C.length;i++)for(let j=i+1;j<C.length;j++){
  const u=F.sub(C[i],C[z]),v=F.sub(C[j],C[z]),h=F.norm(u),w=ix[F.add(C[i],v)];
  if(w<=z||w===i||w===j||B[h]!==1||B[F.norm(v)]!==1||(h!==F.norm(v)&&m((u%7)*Math.floor(v/7)-(v%7)*Math.floor(u/7))===0))continue;
  for(let coord of [x,y]){const roots=new Set(coord.map(Math.abs));for(let t of roots){let r=[];term(r,t,coord[z]);term(r,t,coord[w]);term(r,t,coord[i],-1);term(r,t,coord[j],-1);forces.push(r)}}
 }

// If an actual horizontal/vertical pin pair has equal singleton radii to
// an observer, the aligned coordinate is its exact arithmetic midpoint.
 function identity(c,coeffs) {
   for (const t of new Set(c.map(Math.abs))) {
     const z=[]; for (const [w,k] of coeffs) term(z,t,w,k);
     forces.push(z);
   }
 }
 for (const [c,o] of [[x,y],[y,x]]) {
   for(let i=0;i<C.length;i++)for(let j=0;j<i;j++)if(o[i]===o[j]){
      for(let k=0;k<C.length;k++)if(i!==k&&j!==k){
        const h=F.norm(F.sub(C[i],C[k]));
        if(B[h]===1&&h===F.norm(F.sub(C[j],C[k])))
           identity(c,[[c[k],2],[c[i],-1],[c[j],-1]]);
      }
      for(let k=0;k<C.length;k++)for(let l=0;l<k;l++){
        if(k===i||k===j||l===i||l===j)continue;
        const h=F.norm(F.sub(C[i],C[k])),g=F.norm(F.sub(C[j],C[k]));
        if(B[h]===1&&B[g]===1&&h===F.norm(F.sub(C[i],C[l]))&&g===F.norm(F.sub(C[j],C[l]))){
          identity(c,[[c[k],1],[c[l],-1]]);
          identity(o,[[o[k],1],[o[l],1],[o[i],-2]]);
        }
      }
    }
 }

 return {res,rv,meta,forces,clauseLists};
}

export function coordinateLift(C,B,caps,limit=30000){
 const {res,rv,meta,forces,clauseLists}=supportEquations(C,B,caps),m=x=>(x%7+7)%7;
 const coord=res.length-1,singleMap=new Map();let D=coord;for(let i=0;i<meta.length;i++)if(!meta[i])singleMap.set(i,D++);
 const normalize=res.findIndex(v=>v!==0);if(normalize<1)throw Error('no unit digit coordinate');const inv=[0,1,4,5,2,3,6],verdict=[];
 for(const mode of ['ring','tangent']){
 const base=Array(D),logs=[];let nodes=0,capped=false;
 function form(terms){const r=new Uint8Array(D+1);let constant=0;for(const [k,c] of terms){const pair=meta[k];if(!pair){const j=singleMap.get(k);r[j]=m(r[j]+c);constant+=c*rv[k];}else{const [u,v]=pair;r[u-1]=m(r[u-1]+c*res[v]);r[v-1]=m(r[v-1]+c*res[u]);constant+=c*res[u]*res[v];}}
 if(m(constant)){r.fill(0);r[D]=1;}else if(mode==='ring')r[D]=m(constant/7);return r;}
 function reduce(r){for(let i=D-1;i>=0;i--)if(r[i]&&base[i]){const c=r[i],a=base[i];for(let j=0;j<i;j++)r[j]=m(r[j]-c*a[j]);r[D]=m(r[D]-c*a[D]);r[i]=0;}let i=D-1;while(i>=0&&!r[i])i--;return i;}
 function insert(w){const r=w.slice(),i=reduce(r);if(i<0)return !r[D];const t=inv[r[i]];for(let j=0;j<=D;j++)r[j]=r[j]*t%7;base[i]=r;logs.push(i);return true;}
 function undo(mark){while(logs.length>mark)base[logs.pop()]=null;}
 const pin=new Uint8Array(D+1);pin[normalize-1]=1;insert(pin);
 if(forces.some(f=>!insert(form(f)))){verdict.push({mode,ok:false,nodes:0});continue;}
 const initial=logs.length,clauses=clauseLists.map(pair=>pair.map(form));
 function mobile(){if(mode==='ring')return true;for(let i=0;i<coord;i++){const r=new Uint8Array(D+1);r[i]=1;if(reduce(r)>=0||r[D])return true;}return false;}
 function search(P){if(++nodes>limit){capped=true;return true;}const mark=logs.length;
 for(;;){if(!mobile()){undo(mark);return false;}let Q=[],changed=false,pick=null,best=1e9;
 for(const pair of P){const a=pair[0].slice(),b=pair[1].slice(),x=reduce(a),y=reduce(b);
 if((x<0&&!a[D])||(y<0&&!b[D]))continue;if(x<0&&y<0){undo(mark);return false;}
 if(x<0||y<0){if(!insert(x<0?b:a))throw Error('unit row');changed=true;continue;}
 const ac=inv[a[x]],bc=inv[b[y]];for(let i=0;i<=D;i++){a[i]=a[i]*ac%7;b[i]=b[i]*bc%7;}
 if(x===y&&a.every((t,i)=>t===b[i])){if(!insert(a))throw Error('equal row');changed=true;continue;}
 Q.push([a,b]);let n=0;for(let i=0;i<D;i++)if(a[i]||b[i])n++;if(n<best){best=n;pick=[a,b];}}
 if(!Q.length){const ok=mobile();undo(mark);return ok;}if(changed){P=Q;continue;}
 const t=logs.length;for(const r of pick){if(insert(r)&&search(Q)){undo(mark);return true;}undo(t);}undo(mark);return false;
 }}
 const ok=search(clauses);verdict.push({mode,ok,nodes,capped,free:D-initial,coordinates:coord});
 }return {ok:verdict.some(v=>v.ok),nodes:verdict.reduce((s,x)=>s+x.nodes,0),capped:verdict.some(v=>v.capped),verdict};
}
