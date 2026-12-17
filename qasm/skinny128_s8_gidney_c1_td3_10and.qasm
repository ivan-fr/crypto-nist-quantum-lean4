OPENQASM 2.0;
include "qelib1.inc";
// circuit: skinny128_s8_gidney_c1_td3_10and
// primitive: skinny128_s8
// n_bits: 8
// model: gidney_and
// mapping: C1_out_of_place
// width: 24
// out_perm: identity
// metrics: w=24 t=40 td=3 toff=0 toff_d=0 and=10 and_dg=2 cnot=123 x=28 meas=2 fd=48 dyn_par=51 qiskit_d=53 td_x_w=72
gate gidney_and_td1 a,b,t,aux { h t; cx t,aux; cx a,t; cx b,t; cx t,a; cx t,b; t aux; tdg a; tdg b; t t; cx t,a; cx t,b; cx b,t; cx a,t; cx t,aux; h t; s t; }
qreg q[24];
creg m[1];
cx q[0],q[17];
cx q[2],q[17];
cx q[3],q[18];
x q[18];
cx q[2],q[19];
x q[19];
x q[7];
x q[6];
x q[3];
x q[2];
x q[1];
gidney_and_td1 q[7],q[6],q[14],q[20];
gidney_and_td1 q[3],q[2],q[13],q[21];
gidney_and_td1 q[19],q[1],q[10],q[22];
gidney_and_td1 q[17],q[18],q[11],q[23];
x q[7];
x q[6];
x q[3];
x q[2];
x q[1];
x q[19];
cx q[2],q[19];
x q[18];
cx q[3],q[18];
cx q[2],q[17];
cx q[0],q[17];
cx q[4],q[14];
cx q[0],q[13];
cx q[6],q[10];
cx q[1],q[11];
x q[14];
x q[13];
x q[11];
x q[10];
gidney_and_td1 q[14],q[13],q[15],q[20];
gidney_and_td1 q[11],q[10],q[16],q[21];
x q[13];
cx q[5],q[15];
cx q[5],q[17];
cx q[13],q[17];
cx q[15],q[18];
x q[18];
x q[7];
x q[15];
gidney_and_td1 q[14],q[17],q[12],q[20];
gidney_and_td1 q[11],q[7],q[19],q[21];
gidney_and_td1 q[10],q[15],q[9],q[22];
gidney_and_td1 q[16],q[18],q[8],q[23];
cx q[3],q[12];
cx q[19],q[8];
cx q[2],q[8];
h q[19];
measure q[19] -> m[0];
if (m == 1) x q[19];
if (m == 1) cz q[11],q[7];
h q[16];
measure q[16] -> m[0];
if (m == 1) x q[16];
if (m == 1) cz q[11],q[10];
x q[7];
cx q[7],q[9];
x q[15];
x q[14];
x q[11];
x q[10];
x q[18];
cx q[15],q[18];
cx q[13],q[17];
cx q[5],q[17];
