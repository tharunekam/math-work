function base5(){
 const pc=Array.from({length:1024},(_,n)=>n.toString(2).replaceAll('0','').length),P=[],T=[],tripVia=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){P.push([i,j]);for(let k=j+1;k<5;k++)T.push([i,j,k]);}
 const idx=(x,l)=>l.findIndex(v=>v.every(z=>x.includes(z)));for(const t of T)tripVia.push(P.reduce((s,z,j)=>s|(z.every(v=>t.includes(v))?1<<j:0),0));
 const quad=Array.from({length:5},(_,v)=>T.reduce((s,z,j)=>s|(!z.includes(v)?1<<j:0),0));let f=Array.from({length:1024},(_,i)=>i).find(m=>pc[m]===7&&!quad.some(q=>(m&q)===q));let cover=Array.from({length:1024},(_,i)=>i).filter(h=>pc[h]===3&&tripVia.every((e,j)=>!(f&(1<<j))||Boolean(e&h)));let aut=[],per=(a,p)=>{if(a.length){a.forEach(x=>per(a.filter(v=>v!==x),[...p,x]));return;}let g=0;for(let i=0;i<T.length;i++)if(f>>i&1)g|=1<<idx(T[i].map(t=>p[t]),T);if(g===f)aut.push(p.map(x=>x));};per([0,1,2,3,4],[]);
 let perm=(m,s)=>P.reduce((v,z,j)=>v|((m>>j&1)?1<<idx(z.map(i=>s[i]),P):0),0);
 let seen=new Set,cases=[];for(let A of cover)for(let B of cover){let k=[A,B].sort((a,b)=>a-b).join(',');if(seen.has(k))continue;cases.push({A,B});for(let s of aut)seen.add([perm(A,s),perm(B,s)].sort((a,b)=>a-b).join(','));}
 return{f,P,T,tripVia,cover,aut:aut.length,cases};
}
function typeTable(){let {f,P,T,tripVia,cover}=base5();let U=cover[0],pc=Array.from({length:1024},(_,n)=>n.toString(2).replaceAll('0','').length),is=Array.from({length:32},(_,x)=>P.reduce((m,[a,b],i)=>m|(((x>>a|x>>b)&1)?1<<i:0),0)),ind=Array.from({length:1024},()=>new Int8Array(32));let ep=Array.from({length:32},(_,x)=>P.reduce((m,[a,b],i)=>m|((x>>a&1)&&(x>>b&1)?1<<i:0),0));for(let m=0;m<1024;m++)for(let V=0;V<32;V++){for(let W=V;;W=(W-1)&V){if(!(ep[W]&m))ind[m][V]=Math.max(ind[m][V],pc[W]);if(!W)break;}}let valid=[];for(let m=0;m<1024;m++)if(tripVia.every((tri,k)=>!(f>>k&1)||(m&tri)!==tri))valid.push(m);let groups=Array.from({length:4},()=>[]);for(let A=0;A<32;A++)for(let B=0;B<32;B++)if(pc[A]+pc[B]<=3){let legal=(U|is[A])&(U|is[B]);for(let m of valid)if(pc[m]>=2&&pc[m]<=5&&!(m&~legal))groups[5-pc[m]].push({A,B,m,h:pc[A]+pc[B]});}return {groups,ind};}
function relax131(){const {groups:g,ind}=typeTable(),hi=g[0];const W=(u,v)=>Math.max(ind[u.m&v.m][u.A|v.A],ind[u.m&v.m][u.B|v.B]);let mat=g.map(ls=>hi.map(a=>ls.map(b=>W(a,b))));let cliques=[];function rec(s,l){if(l.length)cliques.push(l.slice());for(let i=0;i<s.length;i++)rec(s.slice(i+1).filter(v=>mat[0][s[i]][v]===3),l.concat(s[i]));}rec(hi.map((_,i)=>i),[]);let ans=[];
for(let loss of [[3],[2,1],[1,1,1]]){const m=12-loss.length,L=loss.length;let mx=-1,witness=null;function calc(c,ns){let sc=m*(m-1)+2*L*(L-1);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)sc+=ns[i]*ns[j];let rest=[];for(let d of loss){let best=-1,b=-1;for(let t=0;t<g[d].length;t++){let val=0;for(let i=0;i<c.length;i++)val+=mat[d][c[i]][t]*ns[i];if(val>best){best=val;b=t;}}sc+=best;rest.push(b);}if(sc>mx){mx=sc;witness={c,ns,rest};}}
 for(let c of cliques){if(c.length===1)calc(c,[m]);if(c.length===2)for(let i=1;i<m;i++)calc(c,[i,m-i]);if(c.length===3)for(let i=1;i<m-1;i++)for(let j=1;i+j<m;j++)calc(c,[i,j,m-i-j]);}ans.push({loss,mx,witness});}
return{ans,cliques:cliques.length};}
function exactNext131(){const {groups:g,ind}=typeTable(),hi=g[0],lo=g[1];const W=(u,v)=>Math.max(ind[u.m&v.m][u.A|v.A],ind[u.m&v.m][u.B|v.B]);let M=hi.map(u=>hi.map(v=>W(u,v))),H=hi.map(u=>lo.map(v=>W(u,v))),L=lo.map(u=>lo.map(v=>W(u,v)));let cliques=[];function rec(s,l){if(l.length)cliques.push(l);for(let i=0;i<s.length;i++)rec(s.slice(i+1).filter(v=>M[s[i]][v]===3),l.concat(s[i]));}rec(hi.map((_,i)=>i),[]);let out={relaxed_high_distributions:0,branch_survivors:0,triple_nodes:0,maximum:0,certified_threshold:199,attainers:[]};function test(c,ns){out.relaxed_high_distributions++;const m=9;let base=m*(m-1);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)base+=ns[i]*ns[j];let a=lo.map((v,z)=>[z,ns.reduce((s,n,i)=>s+n*H[c[i]][z],0)]).sort((a,b)=>b[1]-a[1]);let level=Math.max(188,out.maximum),mx=a[0][1];if(base+3*mx+12<level)return;out.branch_survivors++;
 for(let i=0;i<a.length;i++){let [si,vi]=a[i];if(base+3*vi+12<level)break;for(let j=i;j<a.length;j++){let[sj,vj]=a[j],ij=L[si][sj];if(base+vi+2*vj+12<level)break;if(base+vi+2*vj+ij+8<level)continue;for(let k=j;k<a.length;k++){let[sk,vk]=a[k];if(base+vi+vj+vk+ij+8<level)break;out.triple_nodes++;let val=base+vi+vj+vk+ij+L[si][sk]+L[sj][sk];if(val>out.maximum){out.maximum=val;out.attainers=[[c,ns,si,sj,sk]];level=Math.max(188,val);}else if(val===out.maximum&&out.attainers.length<3)out.attainers.push([c,ns,si,sj,sk]);}}}}
 for(let c of cliques){if(c.length===1)test(c,[9]);if(c.length===2)for(let i=1;i<9;i++)test(c,[i,9-i]);if(c.length===3)for(let i=1;i<8;i++)for(let j=1;i+j<9;j++)test(c,[i,j,9-i-j]);}return out;}
function prove(){const b=base5(),{P,T,tripVia}=b,pc=x=>x.toString(2).replaceAll('0','').length;
 const tetra=Array.from({length:5},(_,v)=>T.reduce((s,t,i)=>s|(!t.includes(v)?1<<i:0),0));
 const index=t=>T.findIndex(z=>z.every(v=>t.includes(v)));const orbit=new Set;
 function per(a,p){if(a.length){for(let i of a)per(a.filter(z=>z!==i),p.concat(i));return;}
 let k=0;T.forEach((t,i)=>{if(b.f>>i&1)k|=1<<index(t.map(z=>p[z]));});orbit.add(k);}
 per([0,1,2,3,4],[]);let all=0,hitMax=Array(11).fill(0);
 for(let f=0;f<1024;f++){if(tetra.some(t=>(f&t)===t))continue;
 let cover=10;for(let h=0;h<1024;h++){if(pc(h)>=cover)continue;if(tripVia.every((t,i)=>!(f>>i&1)||!!(h&t)))cover=pc(h);}
 for(let i=cover;i<11;i++)hitMax[i]=Math.max(hitMax[i],pc(f));
 if(pc(f)===7){all++;if(!orbit.has(f))throw Error('unrepresented old family');}}
 if(all!==30||orbit.size!==30||b.cover.length!==1)throw Error('boundary verification');
 let profiles=[];for(let K=0;K<=20;K++)for(let i=0;i<=38;i++)for(let rr=0;rr<=10;rr++)for(let f=0;f<=hitMax[Math.floor(K/2)];f++){if(K<2+i+2*rr||i+K>38)continue;const f0=134+K-rr-f;if(f0<=131)profiles.push({K,i,rr,f,f0});}
 if(profiles.length!==1||profiles[0].f0!==131)throw Error('131 profile');
 const {groups:g,ind}=typeTable();const W=(u,v)=>Math.max(ind[u.m&v.m][u.A|v.A],ind[u.m&v.m][u.B|v.B]);
 const largest={};for(const [i,j] of [[0,0],[0,1],[0,2],[0,3],[1,1],[1,2]]){let x=0;for(let a of g[i])for(let b of g[j])x=Math.max(x,W(a,b));largest[[i,j]]=x;}
 if(largest['0,0']>3||g[0].some(z=>W(z,z)>2)||largest['1,1']>4||largest['1,2']>4)throw Error('pair ceiling');
 const relaxed=relax131(),third=exactNext131();
 if(relaxed.ans[0].mx!==191||relaxed.ans[1].mx!==191||third.maximum!==195)throw Error('score');
 return{schema:'w67-17-low-12-common-old131-exclusion-v1',old_five_mask:b.f,old_five_orbit:all,unique_three_pair_transversal:b.cover,all_pair_cover_upper_bounds:hitMax,possible_old131_boundaries:profiles,point_state_count_by_loss:g.map(x=>x.length),maximum_support_by_pair_losses:largest,high_state_cliques:relaxed.cliques,relaxation:relaxed.ans,third_loss_partition_refined:third,required_crossing_triples:199,maximum_crossing_triples:195,remaining:0};
}
if(require.main===module){const fs=require('node:fs');const proof=prove();if(process.argv[2])fs.writeFileSync(process.argv[2],JSON.stringify(proof,null,2)+'\n');console.log(JSON.stringify(proof));}
