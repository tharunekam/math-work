function markDegrees(words){
 const tri=[],n=15;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)tri.push([i,j,k]);
 const pc=new Uint8Array(1<<n);for(let s=1;s<pc.length;s++)pc[s]=pc[s>>1]+(s&1);const out=new Map(),hist={};
 for(const w of words){const deg=Array(n).fill(0),L=Array.from({length:n},()=>new Uint16Array(n));tri.forEach(([i,j,k],e)=>{if(w[e]!=='1')return;deg[i]++;deg[j]++;deg[k]++;L[i][j]|=1<<k;L[j][i]|=1<<k;L[i][k]|=1<<j;L[k][i]|=1<<j;L[j][k]|=1<<i;L[k][j]|=1<<i;});const l54=deg.reduce((a,d,i)=>a|Number(d===54)<<i,0),l56=deg.reduce((a,d,i)=>a|Number(d===56)<<i,0);const key=deg.slice().sort().join(' ');hist[key]=(hist[key]||0)+1;
 for(let v=0;v<n;v++){const W=32767^1<<v,H=new Uint8Array(1<<n);for(let t=1;t<=W;t++){if(t&1<<v)continue;const b=t&-t,rem=t^b;H[t]=H[rem]+pc[L[v][31-Math.clz32(b)]&rem];if(pc[t]<3||H[t]>15)continue;
 // Record the smallest induced hole count for each distribution of degrees.
 const a=[274-deg[v],pc[t],pc[t&l54],pc[t&l56],pc[(W^t)&l54],pc[(W^t)&l56]],s=a.join('/'),old=out.get(s);if(!old||H[t]<old[6])out.set(s,[...a,H[t]]);}
 }}return {records:[...out.values()],hist};
}
function project274(rows,records){
 const hist={},left=[],cases=[];
 for(const row of rows){const [q,d,f,h,b,U,V,a,z]=row;if(V!==274)continue;let ok=false,just=[];
 for(const [dd,t,t54,t56,y54,y56,holes] of records){if(dd!==d||t<z-14||2*t>z||holes>h)continue;
 const ds=(n,low,high)=>[...Array(high).fill(56),...Array(n-low-high).fill(55),...Array(low).fill(54)], td=ds(t,t54,t56),yd=ds(14-t,y54,y56),zv=t-(z-14);
 for(let j=Math.max(0,a-14);2*j<=a;j++){const zu=j-(a-14);for(let s=Math.max(0,j-(14-t));s<=Math.min(t,j);s++){let mandatory=0,possible=true;
 for(const [deg,inside] of [...td.slice(0,s).map(x=>[x,true]),...yd.slice(0,j-s).map(x=>[x,false])]){
 const needed=j+49-deg, k=inside?2:1;
 if(needed>k){if(needed>k+1||b===2||(b===1&&inside)){possible=false;break;}mandatory++;}
 }
 if(!possible||mandatory>f)continue;
 const cap=b===2?14-t-j+s+Math.min(zu,t-s)+Math.min(zv,j-s):b===1?14-s:14;
 if(f>cap)continue;ok=true;just.push([j,t,s]);}
 }}
 if(ok){left.push(row);hist[q]=(hist[q]||0)+1;cases.push({row,sets:[...new Set(just.map(x=>x.join(',')))]});}
 }return {hist,left,cases};
}
function candidates(P,F,oldOnly=null){
 const M=[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275,335,405,486,574,675];
 function C(n,k){if(k<0||k>n)return 0;let v=1;for(let i=1;i<=k;i++)v=v*(n+1-i)/i;return v;}
 function indep(j,h){if(!j)return 0;for(let a=1;a<j;a++){let t=Math.floor(j/a),r=j%a;if((a-r)*C(t,2)+r*C(t+1,2)<=h)return a;}return j;}
 const grouped=[[0,3,0],[0,2,1],[0,1,2],[1,2,0],[1,1,1],[1,0,2],[2,1,0]],detail=[[0,3,0,0],[0,2,1,0],[0,2,0,1],[0,1,1,1],[1,2,0,0],[1,1,1,0],[1,1,0,1],[1,0,1,1],[2,1,0,0]],co=[],sep=[];
 for(let r=0;r<=2;r++)for(let w=0;w<=14;w++)for(let o=0;o<=2;o++){const n=r+w+o;if(n<3||n===18)continue;const limit=r===2&&P[n]?P[n][w]:M[n];
 co.push([grouped.map(([i,j,k])=>C(2-i,r-i)*C(14-j,w-j)*C(2-k,o-k)),C(2,r)*C(14,w)*C(2,o)*limit]);
 if(o===1)for(let name=0;name<2;name++)sep.push([detail.map(([i,j,u,v])=>u<=1-name&&v<=name?C(2-i,r-i)*C(14-j,w-j):0),C(2,r)*C(14,w)*limit]);}
 const pass=(cuts,v)=>cuts.every(([a,b])=>{let x=0;for(let i=0;i<a.length;i++)x+=a[i]*v[i];return x<=b;});
 let counts={},parents={},rows=[],groupedCount=0;
 for(let q=322;q<=334;q++)for(let d=0;d<=220;d++)for(let f=0;f<=14;f++){const e=q-d-f;if(e<0||2*d+e>550||e>182)continue;
 for(let h=0;h<=91;h++)for(let b=0;b<=2;b++){const A=91-h,D=467-q-A-b;if(D<0||D>56||!pass(co,[d,e,f,A,D,b,14]))continue;groupedCount++;
 for(let U=d;U<=275;U++){const V=q+d-f-U;if(V<U||V>275||U-d>91||V-d>91||(oldOnly&&V!==oldOnly))continue;
 for(let a=0;a<=28;a++){const z=D-a;if(z<0||z>28)continue;const su=indep(Math.max(0,a-14),h),sv=indep(Math.max(0,z-14),h);
 if(U>F[15][su]||V>F[15][sv]||!pass(sep,[d,U-d,V-d,f,A,a,z,b,14]))continue;
 let ok=true;for(let i=0;i<=4&&ok;i++)for(let j=0;j<=4;j++){const n=14+i+j;if(n>20)continue;
 const old=d+i*(U-d)+j*(V-d)+i*j*f+C(i,2)*su+C(j,2)*sv;
 const cap=(N,k)=>P[N]?.[k]??M[N],twin=(N)=>Math.min(M[N],i>=2?cap(N,su):M[N],j>=2?cap(N,sv):M[N]);
 if(old>Math.min(twin(n),i&&j?cap(n,f):M[n])){ok=false;break;}
 if(n+1<=20){const per=twin(n+1),zz=i&&j?Math.min(per,cap(n+1,f)):per,zo=i&&j?Math.min(per,cap(n+1,f+1)):per;
 if(2*old+A+i*a+j*z+i*j*b>(2-b)*zz+b*zo){ok=false;break;}}
 if(n+2<=20){let withRoots=old+A+14+i*a+j*z+i*j*b;if(withRoots>Math.min(cap(n+2,14),twin(n+2),i&&j?cap(n+2,f+b):M[n+2])){ok=false;break;}}}
 if(ok){counts[q]=(counts[q]||0)+1;parents[V]=(parents[V]||0)+1;rows.push([q,d,f,h,b,U,V,a,z,su,sv]);}
 }} }}return {counts,parents,rows,groupedCount};
}

const fs=require("node:fs"),path=require("node:path");
const words=fs.readFileSync(path.join(__dirname,"ordinary274.txt"),"utf8").trim().split(/\s+/);
const b=JSON.parse(fs.readFileSync(path.join(__dirname,"../two-outsider-profiles/bounds.json"),"utf8"));
const cs=markDegrees(words),r=project274(candidates(b.P,b.F).rows,cs.records);if(words.length!==280||cs.records.length!==1165||r.left.length!==75||r.hist[333]!==7||r.hist[334]!==68)throw Error("degree projection");console.log(JSON.stringify({degreeTypes:cs.hist,remaining:r.hist}));
