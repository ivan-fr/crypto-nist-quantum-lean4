OPENQASM 2.0;
include "qelib1.inc";
// circuit: ascon_s_gidney_c1_td1
// primitive: ascon_s
// n_bits: 5
// model: gidney_and
// mapping: C1_out_of_place
// width: 20
// out_perm: identity
// metrics: w=20 t=20 td=1 toff=0 toff_d=0 and=5 and_dg=0 cnot=74 x=11 meas=0 fd=20 dyn_par=20 qiskit_d=20 td_x_w=20
gate gidney_and_td1 a,b,t,aux { h t; cx t,aux; cx a,t; cx b,t; cx t,a; cx t,b; t aux; tdg a; tdg b; t t; cx t,a; cx t,b; cx b,t; cx a,t; cx t,aux; h t; s t; }
qreg q[20];
creg m[1];
cx q[0],q[4];
cx q[1],q[0];
cx q[3],q[2];
cx q[0],q[10];
x q[10];
cx q[1],q[11];
x q[11];
cx q[2],q[12];
x q[12];
cx q[3],q[13];
x q[13];
cx q[4],q[14];
x q[14];
gidney_and_td1 q[13],q[2],q[9],q[15];
gidney_and_td1 q[12],q[1],q[8],q[16];
gidney_and_td1 q[11],q[0],q[7],q[17];
gidney_and_td1 q[10],q[4],q[6],q[18];
gidney_and_td1 q[14],q[3],q[5],q[19];
cx q[0],q[5];
x q[10];
cx q[0],q[10];
cx q[1],q[6];
x q[11];
cx q[1],q[11];
cx q[2],q[7];
x q[12];
cx q[2],q[12];
cx q[3],q[8];
x q[13];
cx q[3],q[13];
cx q[4],q[9];
x q[14];
cx q[4],q[14];
cx q[3],q[2];
cx q[1],q[0];
cx q[0],q[4];
cx q[9],q[8];
cx q[5],q[9];
cx q[7],q[6];
x q[7];
