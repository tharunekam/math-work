function linkCapacity(f, C, bu, bv, alphaU, alphaV, h) {
 if(C!==2)return 132;
 const pairs=t=>t*(t-1)/2;
 let best=-1;
 for(let zu=0;zu<=12;zu++)for(let zv=0;zv<=12;zv++){
  const du=bu-12+zu,dv=bv-12+zv;
  if(Math.min(du,dv)<0||du+zu>12||dv+zv>12||turan(du,alphaU)>h||turan(dv,alphaV)>h)continue;
  const good=Math.max(0,f-zu-zv), common=Math.max(0,du+dv+good-12);
  const a=Math.min(f,du,zv),b=Math.min(f,dv,zu);
  const uncovered=Math.max(0,pairs(f)-pairs(a)-pairs(b));
  const upper=132-pairs(du)-pairs(dv)-uncovered-good*common+2*h;
  best=Math.max(best,upper);
 }
 return best;
}
const centres={"173":{"3":{"42":1},"4":{"37":37,"38":1158,"39":11540,"40":33431,"41":26778,"42":5359,"43":138},"5":{"37":806,"38":9208,"39":32091,"40":39910,"41":15339,"42":352},"6":{"37":60,"38":167,"39":126}},"174":{"4":{"39":66,"40":309,"41":327,"42":89},"5":{"38":62,"39":275,"40":430,"41":236}}};
const M=[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275,335,405,486,574],spec={10:[72,73,74,75,75,75,75,74,72],11:[99,100,101,102,102,102,102,102,101,99],12:[132,133,134,135,136,136,136,136,135,133,130],13:[170,171,172,173,174,174,174,174,174,173,171,168],14:[216,217,218,219,220,220,220,220,220,220,219,217,214],15:[270,271,272,273,274,275,275,275,275,275,274,272,269,265],16:[330,331,332,333,334,335,335,335,335,335,335,334,333,329,325]},zero={17:401,18:481,19:571};
function P(n,c){if(spec[n])return spec[n][c];if(n===17&&c===14)return 399;if(c===n-2)return Math.min(M[n],M[n-2]+c*(c+1)/2);return Math.min(M[n],(zero[n]??M[n])+c)}
function turan(s,k){if(!s)return 0;if(!k)return 1000;let a=Math.floor(s/k);return k*a*(a-1)/2+(s%k)*a}
function compatibleF(f,su,sv,C,beta){
 const choose=x=>x*(x-1)/2,loU=Math.max(0,su+f-12),loV=Math.max(0,sv+f-12);
 for(let a=loU;a<=Math.min(su,f);a++)for(let b=loV;b<=Math.min(sv,f);b++){
  
  const common=Math.max(0,a+b-f);if(C>=1&&common)continue;
  if(choose(f)-choose(a)-choose(b)+choose(common)<=beta)return true;
 }return false;
}
function subflags(q,target=333){let slack=q+3790-12*target,nt=0,df=0,cf=0;const list=[];
 const mr=target-269;let minD=1000,maxD=0,delta=[];
 for(let mu=170;mu<=174;mu++)for(let mv=Math.max(mu,344-mu);mv<=174;mv++){
 const pu=q-mv,pv=q-mu;if(pu<mr-26||pv<mr-26)continue;
 for(let f=0;f<=12;f++){let d=mu+mv-q+f;if(d<0||d>136||mu<d||mv<d)continue;
 for(let C=0;C<=2;C++)for(let tu=0;tu<=slack;tu++)for(let tv=0;tu+tv<=slack;tv++){
 const bu=mr-pu-C+tu,bv=mr-pv-C+tv,h=q+bu+bv+C-(target-78);
 if(h<0||h>66||Math.min(bu,bv)<0||Math.max(bu,bv)>24||bu+bv>48-C*f)continue;
 const su=Math.max(0,bu-12),sv=Math.max(0,bv-12);
 if(mu-d+su*(su-1)/2>66+h||mv-d+sv*(sv-1)/2>66+h)continue;
 if(C>=1&&su+sv+f>24)continue;
 if(!compatibleF(f,su,sv,C,132+2*h-su*(su-1)/2-sv*(sv-1)/2-mu-mv+2*d))continue;
 function alphas(m,t,s){let ans=[];const cap=s>=8?168:s===7?171:s===6?173:174;if(m-h>cap)return ans;
 if(s>=7 && m-h===171 && m-d-h>36)return ans;for(let a=0;a<=12;a++){if(m>=173&&!centres[m]?.[a]?.[m-d])continue;if(m+a<179-t||m+a>179||m>(a>=8?168:a===7?171:a===6?173:174)||m-d+a*(a-1)/2>66||turan(s,a)>h)continue;ans.push(a)}return ans}
 let au=alphas(mu,tv,su),av=alphas(mv,tu,sv);if(!au.length||!av.length)continue;
 nt++;let hit=false;for(let a of au)for(let b of av){if(target+(target-269+tu)+a>404 || target+(target-269+tv)+b>404)continue;if(mu+mv-2*d>linkCapacity(f,C,bu,bv,a,b,h))continue;let okay=true;for(let i=0;i<=7&&okay;i++)for(let j=0;j+i<=7&&okay;j++){
 const n=12+i+j,count=d+i*(mu-d)+j*(mv-d)+i*j*f+i*(i-1)/2*a+j*(j-1)/2*b;
 let cap=M[n];if(i>=2)cap=Math.min(cap,P(n,a));if(j>=2)cap=Math.min(cap,P(n,b));if(i&&j)cap=Math.min(cap,P(n,f));if(count>cap)okay=false;
 }for(let i=0;i<=5&&okay;i++)for(let j=0;j+i<=5&&okay;j++){
 const n=14+i+j,du=64+tu,dv=64+tv,uv=f+C;
 const count=78+d-h+i*(du-uv)+j*(dv-uv)+i*j*uv+i*(i-1)/2*a+j*(j-1)/2*b;
 let cap=P(n,12);if(n===17)cap=Math.min(cap,404);if(i>=2)cap=Math.min(cap,P(n,a));if(j>=2)cap=Math.min(cap,P(n,b));if(i&&j)cap=Math.min(cap,P(n,uv));if(count>cap)okay=false;
 }if(okay){hit=true;cf++;list.push([mu,mv,d,f,C,h,tu,tv,a,b]);}}
 if(hit){df++;minD=Math.min(minD,d);maxD=Math.max(maxD,d);if(delta.length<4)delta.push({mu,mv,d,f,C,h,tu,tv,au,av})}
 }}}return {q,nt,df,cf,minD,maxD,delta,list};
}
const output={};for(let q=216;q<=220;q++)output[q]=subflags(q).list.filter(t=>t[6]>0&&t[7]>0);if(output[217].length!==2||output[217].some(t=>t[0]!==172||t[1]!==172||t[4]!==1||t[5]!==1||t[2]<135))throw Error("unexpected q217 profile");console.log(JSON.stringify(output,null,2));
