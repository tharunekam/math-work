function intersectionProjection(rows,F,detail=q=>q===330){
 const C=n=>n*(n-1)/2,alpha=(j,h)=>{for(let a=1;a<j;a++){const x=Math.floor(j/a),k=j%a;if((a-k)*C(x)+k*C(x+1)<=h)return a;}return j;};
 const out=[],hist={},small={};
 for(const row of rows){const [q,d,f,h,b,U,V,a,z]=row;if(V===275||(V===274&&q<334))continue;let found=false,examples=[];
 for(let j=Math.max(0,a-14);2*j<=a;j++){if(U>F[15][alpha(j,h)]||V===274&&j>(b?8:9))continue;let mu=91-C(j)-(U-d)+h;if(mu<0)continue;
 for(let t=Math.max(0,z-14);2*t<=z;t++){if(V>F[15][alpha(t,h)])continue;let mv=91-C(t)-(V-d)+h;if(mv<0)continue;
 for(let s=Math.max(0,j+t-14);s<=Math.min(j,t);s++){
 for(let w=0;w<=(b?0:Math.min(f,s));w++)for(let p=0;p<=Math.min(f-w,j-s);p++)for(let r=0;r<=Math.min(f-w-p,t-s);r++){
 const y=f-w-p-r;if(y>14-j-t+s||b===2&&(r>j-(a-14)||p>t-(z-14)))continue;
 const shared=C(f)-C(w+p)-C(w+r)+C(w);if(shared>mu+mv)continue;
 found=true;if(detail(q))examples.push([j,t,s,w,p,r,y,mu,mv,shared]);
 }}}}
 if(found){out.push(row);hist[q]=(hist[q]||0)+1;if(detail(q))small[row.join('/')]=examples;}}
 return {hist,out,small};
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

const fs=require('node:fs'),path=require('node:path');const b=JSON.parse(fs.readFileSync(path.join(__dirname,'../two-outsider-profiles/bounds.json'),'utf8'));const r=intersectionProjection(candidates(b.P,b.F).rows,b.F);const x=Object.values(r.small);if(x.length!==1||x[0].length!==1||x[0][0].join(',')!=='8,8,8,0,0,0,6,8,8,15')throw Error('330 boundary');for(let w=0;w<=36;w++)if(w+6*(28-Math.ceil(w/6))+14+8>190)throw Error('330 incidence');console.log(JSON.stringify({profiles:r.hist,q330:r.small,oldFourteenUpper:190}));

module.exports={intersectionProjection,candidates};
