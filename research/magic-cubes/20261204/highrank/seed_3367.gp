default(parisizemax,384000000);
E=ellinit([0,0,1,0,4457342501768818422]);
P=[[-705138,2026507850],[-5171012/9,-55777532282/27],[-89905095/64,664657319917/512],[13661460,50538803058]];
print("model ",ellminimalmodel(E)[1..5]);
print("rank ",ellrank(E,3,P));
print("torsion ",elltors(E));
quit;
