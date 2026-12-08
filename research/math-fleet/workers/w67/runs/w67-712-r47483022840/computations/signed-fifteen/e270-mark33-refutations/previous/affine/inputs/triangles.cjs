function clonedTriple(X,Y,Z,A,B,C,ord,hole){const e=[A,B,C],v=[X,Y,Z],p=v.map(t=>t.p),h=v.map(t=>t.h),d=v.map(t=>t.d),b=v.map(t=>t.b);const cp=[A.c,B.c,C.c],hp=[A.h,B.h,C.h];const a=[[0,A.ab,B.ab],[A.ba,0,C.ab],[B.ba,C.ba,0]];
for(let u=0;u<3;u++){let i=(u+1)%3,j=(u+2)%3;let ui=u===0?(i===1?0:1):i===0?(u===1?0:1):2,uj=u===0?(j===1?0:1):j===0?(u===1?0:1):2,ij=i===0?(j===1?0:1):j===0?(i===1?0:1):2;
let bu=b[u]-(1-a[u][i]-a[i][u])-(1-a[u][j]-a[j][u]),du=d[u]-a[u][i]-a[u][j],pu=p[u]-cp[ui]-cp[uj]+ord,hu=h[u]-hp[ui]-hp[uj]+hole,Ue=270-p[i]-p[j]+cp[ij],Uh=19-h[i]-h[j]+hp[ij],Ua=78-28+b[i]+b[j]+a[i][j]+a[j][i];if(pu<0||hu<0||bu<0||du<0)return false;
for(let t=1;t<=3;t++){let c2=t*(t+1)/2,c3=t*(t+1)*(t-1)/6,E=Ue+t*pu+c2*du,H=Uh+t*hu+c2*bu+c3,A=Ua+t*(12-bu),F=E-H,n=13+t;if(F>[0,201,251,308][t]||E>[0,220,275,335][t])return false;
if(t===1&&(F===201&&!(E===212&&A===70||E===214&&A===69||E===216&&A===68||E===217&&A===67)||E===218&&91-A<=30&&H<=17||E===219&&H<21||E===220&&H<24))return false;if(t===2&&(F===251&&(E!==270||A!==78)||2*E+A>(E===275?625:624)||E>=274&&A>75||E===273&&A>76||E>=273&&H<(E===273?27:30)))return false;if(t===3&&(2*E+A>756||E===335&&A>85||E===334&&A>88||E===333&&A>89||E===332&&A>91))return false;}}
return true;}function engine270(L,opts){const O=L.map((x,i)=>{const a=Array.from({length:L.length},()=>[]);for(let [j,ab,ba,h,c4,c5,c6]of opts[i]){let y=L[j],c=13-(x.d-1)*ab-(y.d-1)*ba-c4-c5-c6-h;
a[j].push({ab,ba,h,c,cm:[c4,c5,c6],F:251-(x.p-x.h)-(y.p-y.h)+c-h,req:[c,h,(x.d-1)*ab,(y.d-1)*ba,c4,c5,c6]});}return a;});const memo=new Map;
function tri(x,y,z,A,B,C){const X=L[x],Y=L[y],Z=L[z],ca=+(A.ab&&B.ab),cb=+(A.ba&&C.ab),cc=+(B.ba&&C.ba),fork=ca+cb+cc;
const mx=Math.max(A.F,B.F,C.F),top=mx===159?123:124;let soe=270-X.p-Y.p-Z.p+A.c+B.c+C.c,soh=19-X.h-Y.h-Z.h+A.h+B.h+C.h;
const ade=36+X.b+Y.b+Z.b+A.ab+A.ba+B.ab+B.ba+C.ab+C.ba;
function signed(e,h){let f=e-h;if(h<0||e<0||e>136||f>top||e-2*h>120||3*f-h>366||f===124&&e<=129||e>=133&&h<(e>=135?12:10))return false;if(mx===159&&f===123&&e>=133)return false;
if(e>=133&&((A.F===159&&270-X.p-Y.p+A.c===169)||(B.F===159&&270-X.p-Z.p+B.c===169)||(C.F===159&&270-Y.p-Z.p+C.c===169)))return false;return true;}
let v=0;if(fork){if(!signed(soe,soh))return 0;v=1<<(ca?2:cb?3:Z.d);}else {if(signed(soe-1,soh))v|=1;if(signed(soe,soh-1))v|=2;if(!v)return 0;}
let min6=0,min5=0;
for(let j=0;j<3;j++){const d=j+4,ix=+(X.d===d),iy=+(Y.d===d),iz=+(Z.d===d),N=[1,10,4][j]-ix-iy-iz;const a=X.inc[j]-iy*A.ba-iz*B.ba,b=Y.inc[j]-ix*A.ab-iz*C.ba,c=Z.inc[j]-ix*B.ab-iy*C.ab,ab=A.cm[j]-iz*cc,ac=B.cm[j]-iy*cb,bc=C.cm[j]-ix*ca;
const lo=Math.max(0,ab+ac-a,ab+bc-b,ac+bc-c),hi=Math.min(ab,ac,bc,N-a-b-c+ab+ac+bc);if(lo>hi)return 0;if(d===6)min6=N-a-b-c+ab+ac+bc-hi;if(d>=5){const A0=N-a-b-c+ab+ac+bc-hi,A1=a+b+c-2*(ab+ac+bc)+3*lo;min5+=A0+(d===6?A1:0);}}
let trim=(e)=>e>=134?(min6>0||min5>136-e):e===133&&min6>1;if(!fork){if((v&1)&&trim(soe-1))v^=1;if((v&2)&&trim(soe))v^=2;}else if(trim(soe))return 0;if((v&1)&&!clonedTriple(X,Y,Z,A,B,C,1,0))v^=1;if((v&2)&&!clonedTriple(X,Y,Z,A,B,C,0,1))v^=2;if(fork&&v&&!clonedTriple(X,Y,Z,A,B,C,0,0))return 0;return v;
}
function outcome(i,j,k){let key=(i*129+j)*129+k;let old=memo.get(key);if(old)return old;const vs=O[i][j],a=O[i][k],b=O[j][k],rs=new Uint8Array(vs.length);for(let u=0;u<vs.length;u++){let s=0;for(let A of a)for(let B of b)s|=tri(i,j,k,vs[u],A,B);rs[u]=s;}memo.set(key,rs);return rs;}
function hall(req,masks,nn){for(let u=1;u<128;u++){let dem=0,available=0;for(let j=0;j<7;j++)if(u&(1<<j))dem+=req[j];for(let j=0;j<nn.length;j++)if(masks[j]&u)available+=nn[j];if(dem>available)return u;}return null;}
function check(P){let vs=[...new Set(P)],N=vs.map(i=>P.filter(z=>z===i).length),all=[],tested=0;for(let a=0;a<vs.length;a++)for(let b=a;b<vs.length;b++){if(a===b&&N[a]<2)continue;let x=vs[a],y=vs[b],nn=N.map((v,i)=>v-+(i===a)-+(i===b));let res=vs.map((t,j)=>nn[j]?outcome(x,y,t):[]),allowed=[];for(let p=0;p<O[x][y].length;p++){let mask=res.map(r=>r[p]||0),h=hall(O[x][y][p].req,mask,nn);tested++;if(h===null)allowed.push(p);}if(!allowed.length)return {empty:[x,y],tested};all.push([x,y,allowed.length]);}return {full:true,tested,all};}
return {O,tri,outcome,hall,check};}
module.exports=engine270;
