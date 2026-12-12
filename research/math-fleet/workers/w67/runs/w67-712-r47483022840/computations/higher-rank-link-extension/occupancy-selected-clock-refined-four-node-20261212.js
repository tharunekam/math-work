// Run with the four pinned inputs in the receipt. Keep predecessor source unchanged.
function refinedReplay(source,prior,prev,local,offsets=[-1]){
 const replacements=[
 ['[[0,3n],[1,12n],[2,16n],[3,25n]]','[[0,15n],[1,61n],[2,105n],[3,151n]]'],
 ['((28n-num)*l+num*h)/28n','((166n-num)*l+num*h)/166n'],
 ['184n*(four[i]+four[i+3])+167n*(four[i+1]+four[i+2])','5437n*(four[i]+four[i+3])+6983n*(four[i+1]+four[i+2])'],
 ['/(702n*dt)','/(24840n*dt)']];
 for(const [a,b] of replacements){if(source.split(a).length!==2)throw Error('unexpected predecessor');source=source.replace(a,b);}
 return new Function('prior','prev','local','offsets',source+'\nreturn replay(prior,prev,local,offsets);')(prior,prev,local,offsets);
}
function refinedMomentRegression(){
 let checks=0;
 for(let j=1n;j<=201n;j++){
  let n=5437n*4624n**j+6983n*484n**j,d=12420n*6889n**j;
  let o=184n*121n**j+167n*4n**j,e=351n*196n**j;
  if(n*(2n*j+1n)>d||n*e<o*d)throw Error('moment');
  if(j===1n&&n*3n!==d)throw Error('second moment');
  if(j===3n&&5437n*4624n**j*e<=o*d)throw Error('outer base');
  checks++;
 }
 if(4624n*196n<=121n*6889n||4624n*7n>=6889n*5n)throw Error('tail ratios');
 return checks;
}
