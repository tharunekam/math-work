'use strict';
function enumerateBoundary(fedges,K){
const n=5,pc=Array.from({length:1024},(_,i)=>i.toString(2).replaceAll('0','').length),P=[],T=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){P.push([i,j]);for(let k=j+1;k<n;k++)T.push([i,j,k]);}const ti=t=>T.findIndex(p=>p.every(x=>t.includes(x))),pi=t=>P.findIndex(p=>p.every(x=>t.includes(x)));let tv=T.map(t=>P.reduce((v,p,i)=>v|(p.every(x=>t.includes(x))?1<<i:0),0)),quad=Array.from({length:5},(_,i)=>T.reduce((v,t,j)=>v|(!t.includes(i)?1<<j:0),0));let perms=[];function iter(A,b){if(A.length)for(let i of A)iter(A.filter(w=>w!==i),[...b,i]);else perms.push(b);}iter([0,1,2,3,4],[]);const pm=perms.map(W=>{let pair=P.map(p=>1<<pi(p.map(i=>W[i]))),tri=T.map(p=>1<<ti(p.map(i=>W[i]))),a=new Uint16Array(1024),b=new Uint16Array(1024);for(let i=1;i<1024;i++){let j=31-Math.clz32(i&-i);a[i]=a[i&(i-1)]|pair[j];b[i]=b[i&(i-1)]|tri[j];}return[a,b];});
let crossed=new Uint8Array(1024),out=[];for(let f=0;f<1024;f++){if(pc[f]!==fedges||crossed[f]||quad.some(t=>(f&t)===t))continue;let stab=[];for(let i=0;i<120;i++){crossed[pm[i][1][f]]=1;if(pm[i][1][f]===f)stab.push(i);}let hole=Array.from({length:1024},(_,i)=>i).filter(h=>pc[h]<=K&&tv.every((p,k)=>!(f>>k&1)||Boolean(h&p)));let seen=new Set;for(let A of hole)for(let B of hole){if(A>B||pc[A]+pc[B]!==K||seen.has(A*1024+B))continue;out.push({f,A,B});for(let i of stab){let a=pm[i][0][A],b=pm[i][0][B];seen.add(Math.min(a,b)*1024+Math.max(a,b));}}}
return{out,P,T,tv};}
function states5(bound,P,tv,floor=0){const {f,A,B}=bound,pc=Array.from({length:1024},(_,n)=>n.toString(2).replaceAll('0','').length),is=Array.from({length:32},(_,x)=>P.reduce((m,[a,b],i)=>m|(((x>>a|x>>b)&1)?1<<i:0),0));let valid=[];for(let m=0;m<1024;m++)if(tv.every((t,k)=>!(f>>k&1)||(m&t)!==t))valid.push(m);let groups=Array.from({length:11},()=>[]);for(let x=0;x<32;x++)for(let y=0;y<32;y++)if(pc[x]+pc[y]<=3){let legal=(A|is[x])&(B|is[y]);for(let m of valid)if(pc[m]>=floor&&!(m&~legal))groups[pc[m]].push({A:x,B:y,m,h:pc[x]+pc[y]});}return groups;}
function generalProfile(fedges,K,which,t,lambda,I,losses,returnWits=false,limit=20000000){
const gen=enumerateBoundary,states=states5,bx=gen(fedges,K),b=bx.out[which],st=states(b,bx.P,bx.tv,1),g=Array.from({length:5},(_,i)=>st[5-i]);
const J=38-K-I,m=12-losses.length,T=losses.length,pc=Array.from({length:32},(_,n)=>n.toString(2).replaceAll('0','').length),pairs=Array.from({length:32},(_,x)=>bx.P.reduce((s,[a,b],i)=>s|((x>>a&1)&&(x>>b&1)?1<<i:0),0)),ind=Array.from({length:1024},(_,f)=>Array.from({length:32},(_,s)=>{let z=0;for(let x=s;;x=(x-1)&s){if(!(pairs[x]&f))z=Math.max(z,pc[x]);if(!x)break;}return z;}));const W=(u,v)=>{let d=ind[u.m&v.m];let z=Math.max(d[u.A|v.A],d[u.B|v.B]);if(I&&u.h<=2&&v.h<=2)z=Math.max(z,d[31]-t);return z;};let H=g[0],HH=H.map(u=>H.map(v=>W(u,v))),HLo={};
if(HH.some((row,i)=>row[i]>2))throw Error('clique diagonal');
for(let cl of new Set(losses))HLo[cl]=H.map(u=>g[cl].map(v=>W(u,v)));
let clique=[];function rec(s,l){if(l.length)clique.push(l);if(l.length===m)return;for(let j=0;j<s.length;j++)rec(s.slice(j+1).filter(v=>HH[s[j]][v]>2),l.concat(s[j]));}rec(H.map((_,i)=>i),[]);
let max=175,found=false,nodes=0,dist=0,stopped=false,win=null;function check(c,ns){if(stopped)return;dist++;let base=m*(m-1)+t*I+lambda*(ns.reduce((z,n,i)=>z+n*H[c[i]].h,0)-J);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)base+=ns[i]*ns[j]*(HH[c[i]][c[j]]-2);let groups=[],cache={};
for(let loss of losses){if(!cache[loss])cache[loss]=g[loss].map((v,j)=>[j,lambda*v.h+ns.reduce((z,n,i)=>z+n*HLo[loss][c[i]][j],0)]).sort((a,b)=>b[1]-a[1]);groups.push(cache[loss]);}
// For each pair of loss groups, take a direct exact maximum.
let C=losses.map((l,i)=>losses.map((r,j)=>{if(i>=j)return 0;let key=l<=r?l+':'+r:r+':'+l;if(checked[key]===undefined){let top=0;for(let u of g[l])for(let v of g[r])top=Math.max(top,W(u,v));checked[key]=top;}return checked[key];}));
function search(z,score,sel,start){if(stopped)return;if(z===T){if(score>max){max=score;found=true;win=returnWits?{c,ns,sel}:null;}return;}let after=0;for(let i=z+1;i<T;i++)after+=groups[i][0][1];for(let i=0;i<T;i++)for(let j=Math.max(i+1,z);j<T;j++)after+=C[i][j];
let arr=groups[z];for(let u=start;u<arr.length;u++){let [j,v]=arr[u];if(score+v+after<max)break;let extra=0;for(let k=0;k<z;k++)extra+=W(g[losses[k]][sel[k]],g[losses[z]][j]);if(++nodes>limit){stopped=true;return;}search(z+1,score+v+extra,sel.concat(j),z+1<T&&losses[z+1]===losses[z]?u:0);}}
search(0,base,[],0);}
let checked={};function comp(c,k,left,ns){if(k===c.length-1){if(left>=1)check(c,ns.concat(left));return;}for(let j=1;j<=left-(c.length-k-1);j++)comp(c,k+1,left-j,ns.concat(j));}
for(let c of clique)if(c.length<=m)comp(c,0,m,[]);
return{t,lambda,I,losses,max:found?max:null,upper:stopped?null:max,nodes,dist,stopped,win,checked};}
function score132() {
  function partitions(total,last=total) { if(!total)return [[]];let out=[];for(let z=Math.min(total,last);z>0;z--)for(let t of partitions(total-z,z))out.push([z,...t]);return out; }
  const audit=[];
  for(const [f,K,D,ivals] of [[5,4,1,[0]],[6,6,2,[0]],[7,6,1,[0,1,2]],[7,7,2,[0,1]],[7,8,3,[0]]]){
    const b=enumerateBoundary(f,K);
    for(const I of ivals){
      const F1=192-3*K+I+2*D+3*f,F2=68+2*K-I-D-3*f;
      const rows=[];
      for(let j=0;j<b.out.length;j++){
        const groups=states5(b.out[j],b.P,b.tv);
        const mx=groups.findLastIndex(g=>g.length);
        let result={boundary_index:j,boundary:b.out[j],maximum_ones:mx};
        if(mx<5)throw Error('unexpected lower maximum; check size directly');
        if(mx===5) {
          let cases=[];
          for(let losses of partitions(60-F2)){
            function bound(lambda) {let q=generalProfile(f,K,j,3,lambda,I,losses,false);if(q.stopped)throw Error('search limit exceeded');return {lambda,upper:q.upper,nodes:q.nodes,distributions:q.dist};}
            const estimates=[bound(-2)]; if(estimates[0].upper>=F1)estimates.push(bound(-5));
            const upper=Math.min(...estimates.map(q=>q.upper));cases.push({losses,estimates,upper});}
          result.proved_upper=Math.max(...cases.map(p=>p.upper));result.cases=cases; }
        result.status=mx===5&&result.proved_upper<F1?'excluded':'unresolved';rows.push(result);
      }
      audit.push({F0:132,F1,F2,F3:f,K,I,J:38-K-I,D,excluded:rows.filter(row=>row.status==='excluded').length,unresolved:rows.filter(row=>row.status==='unresolved').length,rows});
    }
  }
  return {schema:'w67-erdos712-order19-s12-core132-maximum-five-v1',parameters:{order:19,edges:574,number_of_degree_90_vertices:17,common_low_neighbors:12,core_edges:132},audit};
}

if(require.main===module){const data=JSON.stringify(score132(),null,2)+'\n';if(process.argv[2])require('node:fs').writeFileSync(process.argv[2],data);else process.stdout.write(data);}
