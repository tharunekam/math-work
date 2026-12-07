'use strict';
// Exact critical-scale circle packing for a dilated two-site seed {0,t}.
function optimize(h) {
  if (!Number.isInteger(h)||h<2||h>6) throw Error('verified integer ranges require orders 2 through 6');
  const labels=[];
  for(let k=1;k<=h;k++)for(let a=0;a<=h-k;a++)labels.push([a,k]);
  const classes=new Map();
  for(const [a,k] of labels)for(const [b,l] of labels){
    if(a===b&&k===l)continue;
    const A=a-b,B=k-l,key=A+','+B,prev=classes.get(key);
    if(!prev||k>prev[2])classes.set(key,[A,B,k]);
  }
  const forms=[...classes.values()];
  const planes=[[1,0,0,0],[1,0,0,1],[0,1,0,0],[0,1,0,1]];
  for(const [A,B,K] of forms){
    const lo=Math.min(A,0)+Math.min(B,0),hi=Math.max(A,0)+Math.max(B,0);
    for(let n=lo-1;n<=hi;n++)planes.push([A,B,-K,n]);
  }
  function det(a,b,c,d,e,f,g,h,i){return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g);}
  let dm=0,dd=1,w=null,candidates=0,vertices=0,tests=0;
  for(let i=0;i<planes.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
    const [a,b,c,r]=planes[i],[d,e,f,s]=planes[j],[g,h,i0,t]=planes[k];candidates++;
    let den=det(a,b,c,d,e,f,g,h,i0);if(!den)continue;
    let dnum=det(a,b,r,d,e,s,g,h,t);
    if(den<0){dnum=-dnum;}
    const abs=Math.abs(den);
    if(dnum<=0||dnum>abs||dnum*dd<=dm*abs)continue;
    let x=det(r,b,c,s,e,f,t,h,i0),y=det(a,r,c,d,s,f,g,t,i0);
    if(den<0){x=-x;y=-y;}
    if(x<0||y<0||x>abs||y>abs)continue;vertices++;
    let pass=true;
    for(const [A,B,K] of forms){tests++;let v=(A*x+B*y)%abs;if(v<0)v+=abs;
      if(v<K*dnum){pass=false;break;}}
    if(pass){dm=dnum;dd=abs;w=[x,y,dnum,abs];}
  }
  if(!w)throw Error('no feasible packing');
  function gcd(a,b){return b?gcd(b,a%b):a;}
  const g=gcd(dm,dd);
  return {order:h,scale_numerator:dd/g,scale_denominator:dm/g,
    certificate_coordinates_x_y_d_common_denominator:w,labels:labels.length,
    directed_difference_classes:forms.length,planes:planes.length,
    triples_examined:candidates,improving_vertices_in_box:vertices,exact_constraint_tests:tests};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(optimize(Number(process.argv[2])),null,2));
if(typeof module!=='undefined')module.exports={optimize};
