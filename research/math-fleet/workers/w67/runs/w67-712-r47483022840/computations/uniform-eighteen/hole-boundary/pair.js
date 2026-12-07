
function descriptors(){
 const rows=[];
 for(let s=0;s<=6;s++)for(let u=0;u<=1;u++)for(let g=0;g+u<=4;g++)for(let b=0;b<=11-u;b++){
  const t=5*b-19-u+s-2*g,inn=11-u-b,h=5+g-s;
  if(t<0||t>5-u||t>inn||h<0||2*g-b < -5)continue;
  rows.push({s,u,g,b,t,inn,h,p:80+g,d:6+u});
 }
 return rows;
}
function pairOptions(i,j){
 const options=[];
 for(let dir=0;dir<3;dir++){
  const ij=Number(dir===1),ji=Number(dir===2),ar=ij+ji;
  const highI=i.t-j.u*ji,highJ=j.t-i.u*ij,lowI=i.inn-i.t-(1-j.u)*ji,lowJ=j.inn-j.t-(1-i.u)*ij;
  const high=5-i.u-j.u,low=13-(1-i.u)-(1-j.u);
  if(Math.min(highI,highJ,lowI,lowJ)<0||Math.max(highI,highJ)>high||Math.max(lowI,lowJ)>low)continue;
  const lowHigh=Math.max(0,highI+highJ-high),upHigh=Math.min(highI,highJ),lowLow=Math.max(0,lowI+lowJ-low),upLow=Math.min(lowI,lowJ);
  for(let ch=lowHigh;ch<=upHigh;ch++)for(let cl=lowLow;cl<=upLow;cl++){
   const f=cl+ch+(5+i.u)*ij+(5+j.u)*ji;
   for(let h=0;h<=Math.min(i.h,j.h,16-f);h++){
    const c=16-f-h,q=c-h,delta=9+i.s+j.s-q;
    const e16=484-i.p-j.p+c,a16=79+i.b+j.b+ar,h16=32-i.h-j.h+h;
    if(delta<0||h16<0||e16>335||e16-2*h16>304||2*e16+a16>756||4*e16+3*a16>1603)continue;
    if((e16===335&&(a16>85||high-(highI+highJ-ch)>0))||(e16===334&&(a16>88||(a16===88&&h16<=23)))||(e16===333&&a16>89))continue;
    let legal=true;
    for(const [x,y,xy,yx,xn,yl] of [[i,j,ij,ji,highI,lowJ],[j,i,ji,ij,highJ,lowI]]){
     const de=x.p-y.p+x.d-c-xy,da=y.b-x.b-ar;
     const frep=xy?1:yx?0:-1;
     if(de>0||(de===0&&da>0)||de+3*da>0||x.s-y.s-q+x.d-x.b-frep>0){legal=false;break;}
     if(de===0&&da===0){
      if(x.u===0&&xy){legal=false;break;}
      
      if(xn>ch||yl>cl){legal=false;break;}
     }
    }
    if(legal)options.push([ij,ji,ji*j.u,ch,cl,h,delta,c]);
   }
  }
 }
 return options;
}

module.exports={descriptors,pairOptions};
