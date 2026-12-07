import {negativePartPSD} from './quadratic_minorant.mjs';
import {rayHalves, midpoint} from './capacity_geometry.mjs';
// Solve the finite positive matrix game on the selected constraints and policies.
// The added constant makes the tableau feasible with only slack variables.
function restrictedGame(rows, policies, columns) {
  const m=rows.length,n=policies.length,vars=m+n,eps=1e-9;
  const a=rows.map((row,i)=>Float64Array.from({length:vars+1},(_,j)=>{
    if(j<n) return 1+20*columns[policies[j]].cost[row];
    return Number(j===n+i||j===vars);
  }));
  const reduced=Float64Array.from({length:vars+1},(_,j)=>Number(j<n));
  const basis=rows.map((_,i)=>n+i);
  for(let step=0;step<5000;step++) {
    let entering=-1,high=eps;
    for(let j=0;j<vars;j++) if(reduced[j]>high) {high=reduced[j];entering=j;}
    if(entering<0) break;
    let leaving=-1,best=Infinity;
    for(let i=0;i<m;i++) if(a[i][entering]>eps) {
      const q=a[i][vars]/a[i][entering];
      if(q<best-eps||(Math.abs(q-best)<eps&&(leaving<0||basis[i]<basis[leaving]))) {best=q;leaving=i;}
    }
    if(leaving<0) throw Error('unbounded sampling tableau');
    const pivot=a[leaving],scale=pivot[entering];
    for(let j=0;j<=vars;j++) pivot[j]/=scale;
    for(let i=0;i<m;i++) if(i!==leaving) {
      const q=a[i][entering];
      if(q) for(let j=0;j<=vars;j++) a[i][j]-=q*pivot[j];
    }
    const price=reduced[entering];
    for(let j=0;j<=vars;j++) reduced[j]-=price*pivot[j];
    basis[leaving]=entering;
    if(step===4999) throw Error('pivot limit');
  }
  const opt=-reduced[vars], x=policies.map(()=>0);
  for(let i=0;i<m;i++) if(basis[i]<n) x[basis[i]]=a[i][vars]/opt;
  const primal=policies.map((key,i)=>[key,x[i]]).filter(t=>t[1]>1e-8);
  const dual=rows.map((key,i)=>[key,-reduced[n+i]/opt]).filter(t=>t[1]>1e-8);
  return {primal,dual};
}

export function mixedSearch(adj, sites, cacheLimit=1800) {
  const n=sites.length, cache=new Map();
  const total=a=>a.reduce((s,x)=>s+x,0);
  const edges=sites.map(i=>sites.map(j=>(adj[i]>>j)&1));
  function options(vertex,limit) {
    const key=limit+';'+vertex.join(',');
    if(cache.has(key)) return cache.get(key);
    const {all,S}=rayHalves(adj,{sites,vertices:[vertex]})[0];
    const bank=all.map((h,id)=>({id,y:h.y,e:h.val,d:edges.map(row=>row.reduce((s,v,k)=>s+v*h.y[k],0))})).sort((a,b)=>a.e-b.e);
    const used=new Uint8Array(bank.length),distance=new Float64Array(bank.length);
    distance.fill(Infinity);
    const selected=[];
    for(let k=0;k<Math.min(limit,bank.length);k++) {
      let pick=0,high=-Infinity;
      for(let j=0;j<bank.length;j++) if(!used[j]) {
        const value=k?distance[j]-2*bank[j].e:-bank[j].e;
        if(value>high) {high=value;pick=j;}
      }
      used[pick]=1;selected.push(bank[pick]);
      for(let j=0;j<bank.length;j++) {
        let d=0;
        for(let i=0;i<n;i++) d+=Math.abs(bank[j].y[i]-bank[pick].y[i]);
        distance[j]=Math.min(distance[j],d/(2*S));
      }
    }
    if(cache.size>=cacheLimit) cache.clear();
    cache.set(key,selected);
    return selected;
  }
  function solve(vertices, limit=24, iterations=100) {
    const N=vertices.length,h=vertices.map(v=>options(v,limit)), mass=vertices.map(total);
    let seed=74148831;
    const random=()=>{seed=seed*16807%2147483647;return seed/2147483647;};
    const rows=[],table=Array.from({length:N},()=>Array(N)),forced=[];
    for(let i=0;i<N;i++) for(let j=0;j<i;j++) {
      const nj=h[j].length,mat=new Float64Array(h[i].length*nj);let low=Infinity;
      for(let a=0;a<h[i].length;a++) for(let b=0;b<nj;b++) {
        let x=0;for(let k=0;k<n;k++) x+=h[i][a].y[k]*h[j][b].d[k];
        mat[a*nj+b]=x;low=Math.min(low,x);
      }
      const row={i,j,mat,nj,den:8*mass[i]*mass[j],forced:50*low>=8*mass[i]*mass[j]};
      rows.push(row);table[i][j]=table[j][i]=row;if(row.forced) forced.push(row);
    }
    const comps=[],cid=Array(N).fill(-1);
    for(let i=0;i<N;i++) if(cid[i]<0) {
      const g=[i],id=comps.length;cid[i]=id;
      for(let z=0;z<g.length;z++) for(const r of forced) {
        const j=r.i===g[z]?r.j:r.j===g[z]?r.i:-1;
        if(j>=0&&cid[j]<0){cid[j]=id;g.push(j);}
      }
      comps.push(g);
    }
    const config=comps.map(group=>{
      const all=[];
      function fill(prefix) {
        if(all.length>=12000) return;
        if(prefix.length===group.length){all.push(prefix);return;}
        const i=group[prefix.length];
        for(let a=0;a<h[i].length;a++) {
          let ok=true;
          for(let k=0;k<prefix.length;k++) {
            const r=table[i][group[k]];
            const idx=i===r.i?a*r.nj+prefix[k]:prefix[k]*r.nj+a;
            if(r.forced&&50*r.mat[idx]>r.den){ok=false;break;}
          }
          if(ok) fill([...prefix,a]);
        }
      }
      fill([]);return all;
    });
    if(config.some(group=>!group.length))return {witness:null,bad:forced.map(r=>[r.i,r.j,1])};
    const active=rows.filter(r=>!r.forced), columns=[],index=new Map();
    const raw=(r,s)=>r.mat[s[r.i]*r.nj+s[r.j]]/r.den;
    function add(s) {
      const key=s.join(',');if(index.has(key))return index.get(key);
      const id=columns.length;columns.push({s,cost:active.map(r=>raw(r,s))});index.set(key,id);return id;
    }
    function randomPolicy(){
      const s=Array(N);
      for(let g=0;g<comps.length;g++){
        const c=config[g][Math.floor(random()*config[g].length)];
        comps[g].forEach((v,k)=>s[v]=c[k]);
      }
      return s;
    }
    function respond(dual,starts){
      const prices=comps.map((_,g)=>dual.filter(([r])=>cid[active[r].i]===g||cid[active[r].j]===g));
      let best=null,minimum=Infinity;
      for(let trial=0;trial<starts;trial++) {
        const s=randomPolicy();
        for(let pass=0;pass<12;pass++) {
          let changed=false;const offset=Math.floor(random()*comps.length);
          for(let u=0;u<comps.length;u++) {
            const g=(u+offset)%comps.length, costs=prices[g];
            if(!costs.length) continue;
            let low=Infinity,chosen=null;const before=comps[g].map(v=>s[v]);
            for(const c of config[g]) {
              comps[g].forEach((v,k)=>s[v]=c[k]);
              let value=0;for(const [r,p] of costs) value+=p*raw(active[r],s);
              if(value<low-1e-12){low=value;chosen=c;}
            }
            if(chosen.some((v,k)=>v!==before[k])) changed=true;
            comps[g].forEach((v,k)=>s[v]=chosen[k]);
          }
          if(!changed) break;
        }
        let value=0;for(const [r,p] of dual)value+=p*raw(active[r],s);
        if(value<minimum){minimum=value;best=s.slice();}
      }
      return add(best);
    }
    const R=[0],C=[add(randomPolicy())];let best=Infinity,solution=null;
    if(!active.length) solution=[[C[0],1]];
    else for(let t=0;t<iterations;t++) {
      const {primal,dual}=restrictedGame(R,C,columns);
      let max=-1,worst=0;
      for(let r=0;r<active.length;r++){
        let value=0;for(const [j,p] of primal)value+=p*columns[j].cost[r];
        if(value>max+1e-13){max=value;worst=r;}
      }
      if(max<best){best=max;solution=primal;}
      if(best<.0199999) break;
      const id=respond(dual,t<20?4:9);
      if(R.includes(worst)&&C.includes(id))break;
      if(!R.includes(worst))R.push(worst);
      if(!C.includes(id))C.push(id);
    }
    const Q=1000000;
    const coeff=solution.map(([j,p])=>({j,a:Math.floor(Q*p),frac:Q*p%1}));
    const rest=Q-coeff.reduce((s,x)=>s+x.a,0);
    coeff.sort((a,b)=>b.frac-a.frac).slice(0,rest).forEach(x=>x.a++);
    if(coeff.some(x=>x.a<0)||coeff.reduce((s,x)=>s+x.a,0)!==Q) throw Error('mixture');
    const bad=[];
    for(const r of rows) {
      let num=0;
      for(const {j,a} of coeff) {const s=columns[j].s;num+=a*r.mat[s[r.i]*r.nj+s[r.j]];}
      if(!Number.isSafeInteger(50*num)||!Number.isSafeInteger(Q*r.den))throw Error('integer comparison overflow');
      if(50*num>Q*r.den)bad.push([r.i,r.j,num/(Q*r.den)]);
    }
    bad.sort((a,b)=>b[2]-a[2]);
    const candidate=coeff.filter(c=>c.a).map(c=>[c.a,...columns[c.j].s.map((v,k)=>h[k][v].id)]);
    if(!bad.length)return {witness:candidate,bad};
    const G=vertices.map((_,i)=>vertices.map((_,j)=>{
      let t=0n;
      for(const {j:id,a} of coeff)if(a){
        const s=columns[id].s, v=h[i][s[i]].y, d=h[j][s[j]].d;
        let z=0;for(let k=0;k<n;k++)z+=v[k]*d[k];
        t+=BigInt(a)*BigInt(z);
      }
      return 4n*BigInt(Q)*BigInt(mass[i])*BigInt(mass[j])-25n*t;
    }));
    if(negativePartPSD(G))return {witness:{psd:candidate},bad:[]};
    return {witness:null,bad};
  }
  return solve;
}
