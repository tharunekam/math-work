function bindReflect(sources, original) {
 const out={...sources},pk='medium-primitive-54.js',dk='direct-primitive-54.js';
 const ka='return {gain,independent,headSlope',kd='if(refl>best){best=refl;at="reflection";}';
 if(out[pk].split(ka).length!==2||out[dk].split(kd).length!==2)throw Error('additional block marker');
 out[pk]=out[pk].replace(ka,'return {deltaSq,maxRow,gain,independent,headSlope');
 out[dk]=out[dk].replace(kd,kd+"const positive=require('./reflected-cell').bound(require('./reflected-lags.json'),L,lo,hi,y,false);if(positive>best){best=positive;at='conditioned even reflection';}");
 out['reflected-cell.js']=original.replace('loss=centralSmall?q(49,400):q(1,4);','loss=n%2n?(centralSmall?q(49,400):q(1,4)):q(0);');return out;
}
module.exports={bindReflect};
