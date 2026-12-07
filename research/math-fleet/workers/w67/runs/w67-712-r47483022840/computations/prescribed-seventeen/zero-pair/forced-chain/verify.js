function noChain2(){const result={};for(let p=67;p<=69;p++){const S=138-2*p,A=1674-24*p,q=401-2*p,threshold=p-51;const partitions=[];function parts(rem,lo,vec){if(!rem){partitions.push([...vec]);return;}for(let k=lo;k<=rem;k++){vec.push(k);parts(rem-k,k,vec);vec.pop();}}parts(S,1,[]);
for(const special of partitions){const r=15-special.length,key=p+':'+special.join(','),out={degree:0,local:0,feasible:[]};result[key]=out;for(let n0=0;n0<=r;n0++)for(let n1=0;n1<=r-n0;n1++){const rg=[...Array(n0).fill(p-60),...Array(n1).fill(p-59),...Array(r-n0-n1).fill(p-58)],sg=[];function visit(sum){const j=sg.length;if(j<special.length){const low=Math.ceil((71+special[j]-(330-q))/2),high=Math.min(p-58+special[j],14);for(let k=low;k<=high&&sum+k<=2*p;k++){if(j&&special[j]===special[j-1]&&k<sg[j-1])continue;sg.push(k);visit(sum+k);sg.pop();}return;}if(sum!==2*p)return;out.degree++;const L=[...rg,...sg],ss=[...Array(r).fill(0),...special],sumA=L.map((k,i)=>2*k+11*ss[i]+S-16),lo=Array(15).fill(0),reqH=Array(15).fill(0),ub=Array(15).fill(0);for(let i=0;i<15;i++){let low=0,eq=0,lowH=0,eqH=0;for(let z=0;z<15;z++)if(z!==i&&(i<r||z<r)){if(L[i]+L[z]<threshold||L[i]+L[z]>threshold+2){low++;if(z>=r)lowH++;}else if(L[i]+L[z]===threshold){eq++;if(z>=r)eqH++;}}if(low+Math.max(0,L[i]-(14-eq))>sumA[i])return;if(i<r){reqH[i]=lowH+Math.max(0,L[i]-(14-eqH));lo[i]=low-lowH;ub[i]=Math.min(r-1,sumA[i]-reqH[i]);}else{reqH[i]=low+Math.max(0,L[i]-(14-eq));}}
for(let full=0;full<(1<<special.length);full++){const req=reqH.slice();for(let k=r;k<15;k++)if(full>>(k-r)&1)req[k]=r;let HH=0;for(let i=r;i<15;i++)for(let j=i+1;j<15;j++)HH+=Math.min(((full>>(i-r)&1)&&(full>>(j-r)&1)?9:3)+ss[i]+ss[j],sumA[i]-req[i],sumA[j]-req[j]);{
const m=15-r,gcap=sg.map((z,h)=>{if(full>>h&1)return 80;let dmin=52;for(const x of rg)for(const e of [0,1]){const d=p-x-z+e;if(d>=50&&d<=51)dmin=Math.min(dmin,d);}return dmin===52?-1:102-2*dmin;});if(gcap.includes(-1))continue;
const base=Array(m).fill(0),arr=[];for(let h=0;h<m;h++)for(let z=0;z<h;z++){const b=1+special[h]+special[z];arr.push([h,z,b,Math.min(9+special[h]+special[z],(Math.min(gcap[h],gcap[z]))+b)]);}
let maxHH=-1;const dat=Array(m).fill(0),ex=Array(m).fill(0);function pick(k,total){if(k===arr.length){maxHH=Math.max(maxHH,total);return;}const [h,z,b,upp]=arr[k];for(let n=upp;n>=0;n--){const u=Math.max(0,n-b);if(dat[h]+n>sumA[r+h]-req[r+h]||dat[z]+n>sumA[r+z]-req[r+z]||ex[h]+u>gcap[h]||ex[z]+u>gcap[z])continue;dat[h]+=n;dat[z]+=n;ex[h]+=u;ex[z]+=u;pick(k+1,total+n);dat[h]-=n;dat[z]-=n;ex[h]-=u;ex[z]-=u;}}pick(0,0);if(maxHH<0)continue;HH=Math.min(HH,maxHH);
}let specialMass=0,hr=0;for(let i=r;i<15;i++){specialMass+=sumA[i];hr+=req[i];}HH=Math.min(HH,Math.floor((specialMass-hr)/2));const upEdges=A-specialMass+HH,minEdges=r*(r-1)/2-Math.floor(r*r/3);if(upEdges<minEdges)continue;const ds=lo.slice(0,r);let room=2*upEdges-ds.reduce((a,b)=>a+b,0);if(room<0||ds.some((x,j)=>x>ub[j]))continue;while(room>0){let best=-1;for(let i=0;i<r;i++)if(ds[i]<ub[i]&&(best<0||ds[i]<ds[best]))best=i;if(best<0)break;ds[best]++;room--;}const caro=ds.reduce((a,k)=>a+1/(k+1),0);if(ds.reduce((a,k)=>a+360360/(k+1),0)>1081080)continue;const nh=rg.filter(x=>2*x===threshold+2).length;if(upEdges<nh*(nh-1)/2-Math.floor(nh*nh/4))continue;out.local++;out.feasible.push({rg:[n0,n1,r-n0-n1],sg:[...sg],upEdges,caro,full});}}visit(rg.reduce((a,b)=>a+b,0));}}}return result;}
function mixed1(data){
const answers={};for(const f of data){const k=f.rg[1], r=11,nh=11-k, ml=2*k+4*(11-k), g=f.sg,F=f.full,U=f.upEdges,sm=g.map(z=>2*z-1), arcs=Array(4).fill(0),mat=Array.from({length:4},()=>Array(4).fill(0)), edges=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]], tkey=k+':'+g.join('.')+':'+F;let mats=0,domCount=0,colPass=0,budgetPass=0;const retained=[];
function domains(l,global,rows){
 const sumA=2*l-12;const minZReg=0,opts=[];
 const emin=nh*(nh-1)/2-Math.floor(nh*nh/4);
 for(let mask=0;mask<16;mask++){if(mask&F)continue;const minn=[0,1,2,3].map(h=>mask>>h&1?0:1),cap=[0,1,2,3].map(h=>Math.min(4,rows[h],sumA));
 let errs=[],valid=true;
 for(let h=0;h<4;h++)if(mask>>h&1){const ds=[67-l-g[h],68-l-g[h]].filter(x=>x===50||x===51);if(!ds.length)valid=false;errs[h]=ds.length?102-2*Math.min(...ds):0;for(let j=0;j<4;j++)if(j!==h)minn[j]=Math.max(minn[j],2-mat[h][j]);}
 if(!valid)continue;
 const u=Array(4).fill(0);
 function assign(h,s){if(h===4){for(let i=0;i<4;i++)if(mask>>i&1){let cost=0;for(let j=0;j<4;j++)if(j!==i)cost+=Math.max(0,u[j]+mat[i][j]-3);if(cost>errs[i])return;}opts.push(u.slice());return;}const max=mask>>h&1?0:Math.min(cap[h],sumA-s);for(let w=minn[h];w<=max;w++){u[h]=w;assign(h+1,s+w);}}assign(0,0);
 }return opts;
}
function finish(sum){
 const R=66-sm.reduce((a,b)=>a+b,0)+sum,minH=nh*(nh-1)/2-Math.floor(nh*nh/4),minR=55-Math.floor(121/3);if(R<Math.max(minR,minH))return;
 const rows=sm.map((v,h)=>v-arcs[h]);if(rows.some(x=>x<0))return;
 mats++;const dl=k?domains(8,R,rows):[],dh=domains(9,R,rows);if(!dh.length||(k&&!dl.length))return;domCount++;
 for(let bit=1;bit<16;bit++){const val=u=>u.reduce((s,a,i)=>s+(bit>>i&1?a:0),0),min=d=>d.length?Math.min(...d.map(val)):0,max=d=>d.length?Math.max(...d.map(val)):0,v=val(rows);if(min(dl)*k+min(dh)*nh>v||v>max(dl)*k+max(dh)*nh)return;}colPass++;
 // Interval minimum/maximum in each row enforce total regular slack and high group triangle-free.
 const sl=dl.length?Math.min(...dl.map(v=>v.reduce((a,b)=>a+b))):0,sh=Math.min(...dh.map(v=>v.reduce((a,b)=>a+b)));
 if(nh*(6-sh)<2*minH)return;
 // Additional bipartite restrictions from Mantel on the neighborhood of any special.
 for(let h=0;h<4;h++){const mx=Math.max(...dh.map(u=>u[h]));if(!mx&&nh*(nh-1)/2>R)return;}
 budgetPass++;if(retained.length<50000)retained.push({u:edges.map(([a,b])=>mat[a][b]),R,rows});}
function visit(j,sum){if(j===6){finish(sum);return;}const [a,b]=edges[j];let hi=Math.min(sm[a]-arcs[a],sm[b]-arcs[b],(F>>a&1)&&(F>>b&1)?11:5);for(let w=0;w<=hi;w++){mat[a][b]=mat[b][a]=w;arcs[a]+=w;arcs[b]+=w;visit(j+1,sum+w);arcs[a]-=w;arcs[b]-=w;}}visit(0,0);answers[tkey]={mats,domCount,colPass,budgetPass,retained};}return answers;}
function run() {
 const coarse=noChain2(); const profiles=coarse["67:1,1,1,1"].feasible;
 if(Object.entries(coarse).some(([k,v])=>k!=="67:1,1,1,1"&&v.local))throw Error("unexpected surplus");
 const mix=mixed1(profiles);const survivors=Object.entries(mix).flatMap(([k,v])=>v.retained.map(row=>({key:k,...row})));
 for(const x of survivors){
  if(x.key==="2:9.9.9.10:0"&&x.R===16){if(9*8/2-Math.floor(81/4)!==16)throw Error("Mantel");continue;}
  if(x.key!=="1:9.9.9.9:0"||x.R!==20)throw Error("uncertified new profile");
  const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
  if(x.u.some(a=>a<3)||[0,1,2,3].some(h=>x.u.reduce((s,v,k)=>s+(pairs[k].includes(h)?v-3:0),0)!==2))throw Error("unsaturated exceptional row");
  if(7*6/2<=x.R||3+4<=6||10*9/2<=x.R)throw Error("terminal arithmetic");
 }
 return {coarse:Object.fromEntries(Object.entries(coarse).map(([k,v])=>[k,{linkDegreeProfiles:v.degree,remaining:v.local}])),second:Object.fromEntries(Object.entries(mix).map(([k,{retained,...counts}])=>[k,counts])),survivors,remaining:0};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(run()));
